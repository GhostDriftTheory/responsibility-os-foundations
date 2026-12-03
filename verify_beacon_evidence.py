#!/usr/bin/env python3
"""③　Beacon観測の保証余裕と、責任の問いによる厳密な細分を検算する。

実行例    python3 verify_beacon_evidence.py
必要環境  Python 3.9 以降の標準ライブラリ。入力不要。結果は標準出力へ。

三角窓・Laplace核・Poisson核の各パラメータは1。間隔128の4個の
一様パルスを観測する。核の積分、区間線形系、閾値の各判定は有理数で
計算する。符号付き状態の局所観測、時間窓と撤回証人、同じ数値証拠を持つ
8個の責任履歴も検算する。
この結果の範囲は明記した信号・誤差・規則・観測項目である。
"""

from collections import defaultdict
from dataclasses import dataclass, replace
from random import Random
from fractions import Fraction as F
from itertools import product
import json


def check(condition, message):
    # -O を付けた実行でも検査を有効にする。
    if not condition:
        raise ValueError(message)


SCALE = 10**14
PI_LOWER = F(3)
PI_UPPER = F(22, 7)
SPACING = 128


def lower_round(x):
    return F(x.numerator * SCALE // x.denominator, SCALE)


def upper_round(x):
    return -lower_round(-x)


def analytic_bounds():
    # ∫ exp(-λ|t|)/(2λ) dt = 2·(1/(2λ))·(1/λ)。
    # 例 λ=2。λ=1 の以後の構成では両規格化が一致する。
    lam = F(2)
    green_mass = 2 * (1 / (2 * lam)) / lam
    normalized_mass = 2 * (lam / 2) / lam
    check(green_mass == 1 / lam**2 and normalized_mass == 1,
          "Green関数と単位質量核の換算に不一致")

    # 原著(3.7)の RHS（λ=1, Ξ=Δ=τ=1/100）は 10 exp(-1/50)/π。
    # exp(-x) ≥ 1-x。真の核は繰り返しの単位質量平均につき max g = 1/2 以下。
    rejected_lower = 10 * (1 - F(1, 50)) / PI_UPPER
    check(rejected_lower == F(343, 110) and rejected_lower > F(1, 2),
          "原式の反例を再現できない")

    # 修正した積分に |u|≤1 の長さ2を含める。|t|≤1/4 の下限は
    # 16 exp(-2)/(41π) > 4/369 > 1/100 （e<3, π<4）。
    diagonal = F(1, 100)
    check(F(4, 369) > diagonal, "対角成分の下限に不一致")
    # k個離れた成分は 1/(1024 k²) 以下。左右各1列、
    # Σ_{k≥1}1/k² ≤ 1 + ∫₁^∞u⁻²du = 2。
    cross_row = 2 * 2 * F(1, 1024)
    margin = diagonal - cross_row
    check(margin == F(39, 6400), "解析的な行余裕に不一致")
    return green_mass, rejected_lower, diagonal, cross_row, margin


def triangular_cdf(x):
    """三角窓 (1-|x|)₊ の分布関数。"""
    if x <= -1:
        return F(0)
    if x <= 0:
        return (x + 1)**2 / 2
    if x < 1:
        return 1 - (1 - x)**2 / 2
    return F(1)


def exp_minus_small(h):
    """exp(-h) の有理包含。0<h≤1。Taylor余項の絶対値 ≤ h⁸¹/81!。"""
    check(0 < h <= 1, "指数の評価域外")
    term = F(1)
    series = term
    for order in range(1, 81):
        term *= -h / order
        series += term
    error = abs(term) * h / 81
    return lower_round(series - error), upper_round(series + error)


def enclose_kernel(offsets):
    """(P*g*w*p)(t) の有理区間。wとpは有限台、gの |y|>16 は別に加算。"""
    h = F(1, 8)
    half_pulse = F(1, 4)
    mass_by_center = defaultdict(F)
    for i in range(16):
        left = -1 + i * h
        window_mass = triangular_cdf(left + h) - triangular_cdf(left)
        for j in range(4):
            pulse_left = -half_pulse + j * h
            combined_center = left + pulse_left + h
            mass_by_center[combined_center] += window_mass * h / (2 * half_pulse)
    check(sum(mass_by_center.values()) == 1, "窓とパルスの質量に不一致")

    q_lo, q_hi = exp_minus_small(h)
    check(0 < q_lo <= q_hi < 1, "指数区間が不正")
    exp_lo = exp_hi = F(1)
    laplace_cells = []
    for k in range(128):
        next_lo = lower_round(exp_lo * q_lo)
        next_hi = upper_round(exp_hi * q_hi)
        mass_lo = max(F(0), (exp_lo - next_hi) / 2)
        mass_hi = (exp_hi - next_lo) / 2
        check(0 <= mass_lo <= mass_hi, "Laplaceセルの質量が不正")
        center = (k + F(1, 2)) * h
        laplace_cells.extend([(center, mass_lo, mass_hi), (-center, mass_lo, mass_hi)])
        exp_lo, exp_hi = next_lo, next_hi

    intervals = {}
    radius = 3 * h / 2  # 独立な3変数の各セルの半径 h/2 の和
    for t in offsets:
        lo = hi = F(0)
        for combined_center, weight in mass_by_center.items():
            for center, mass_lo, mass_hi in laplace_cells:
                distance = abs(t - combined_center - center)
                nearest = max(F(0), distance - radius)
                farthest = distance + radius
                p_lo = 1 / (PI_UPPER * (1 + farthest**2))
                p_hi = 1 / (PI_LOWER * (1 + nearest**2))
                lo += lower_round(weight * mass_lo * p_lo)
                hi += upper_round(weight * mass_hi * p_hi)
        # 積分外は P≤1/π、Pr(|Y|>16)=exp(-16)。
        intervals[t] = (lo, hi + upper_round(exp_hi / PI_LOWER))
    return intervals


def solve_linear(matrix, rhs):
    """有理数のGauss–Jordan消去。"""
    n = len(rhs)
    rows = [list(row) + [v] for row, v in zip(matrix, rhs)]
    for column in range(n):
        pivot = next((i for i in range(column, n) if rows[i][column]), None)
        check(pivot is not None, "中点行列が特異")
        rows[column], rows[pivot] = rows[pivot], rows[column]
        divisor = rows[column][column]
        rows[column] = [entry / divisor for entry in rows[column]]
        for i in range(n):
            if i != column:
                factor = rows[i][column]
                rows[i] = [a - factor * b for a, b in zip(rows[i], rows[column])]
    return [row[-1] for row in rows]


def enclose_first_coefficient(bounds, y, noise):
    n = len(y)
    margin = min(bounds[i][i][0] - sum(bounds[i][j][1] for j in range(n) if i != j)
                 for i in range(n))
    check(margin > 0, "正の対角優位余裕がない")
    midpoint = [[(lo + hi) / 2 for lo, hi in row] for row in bounds]
    uncertainty = max(sum((hi - lo) / 2 for lo, hi in row) for row in bounds)
    xhat = solve_linear(midpoint, y)
    residual = max(abs(v - sum(m * x for m, x in zip(row, xhat)))
                   for v, row in zip(y, midpoint))
    check(residual == 0, "有理消去で解が得られていない")
    error = (noise + residual + uncertainty * max(map(abs, xhat))) / margin
    return margin, xhat[0] - error, xhat[0] + error


def review_status(lo, hi, threshold):
    """規則「x₁>b なら追加審査」の区間判定。"""
    if hi <= threshold:
        return "非適用"
    if lo > threshold:
        return "適用"
    return "保留"


def responsibility_witnesses(numerical_status):
    """現世代での新たな確定を例示。過去の効果の記録は失効後も保持される。"""
    check(numerical_status == "非適用", "この例の前提は追加審査の非適用")
    fields = ("過去判断の権限", "結果の効果証拠", "現在の数値根拠の有効性")
    histories = list(product((False, True), repeat=3))
    # 履行証拠、権限、現在の有効性は独立に確認可能と仮定。
    # 数値根拠が失効すると、過去の閾値評価は保持できても新規確定には使えない。
    # その他の必要条件は全履歴で充足済み。
    # P はこの条件の下での新規確定の可否。
    def can_finalize(history):
        authorized, effect_attested, numeric_evidence_live = history
        return authorized and effect_attested and numeric_evidence_live

    witnesses = {}
    for i, field in enumerate(fields):
        collisions = []
        for left in histories:
            for right in histories:
                same_visible = left[:i] + left[i+1:] == right[:i] + right[i+1:]
                if same_visible and can_finalize(left) and not can_finalize(right):
                    collisions.append((left, right))
        check(len(collisions) == 1, f"{field} を落とした反例の個数に不一致")
        witnesses[field] = collisions[0]
    coarse_classes = len({numerical_status for _ in histories})
    full_classes = len({(numerical_status, *history) for history in histories})
    check((coarse_classes, full_classes) == (1, 8), "責任の問合せによる細分に不一致")
    return {"数値証拠の類数": coarse_classes, "三つの責任照会の答えの類数": full_classes,
            "ビット順": fields, "一項を隠すと新規確定の答えが割れる履歴対": witnesses}


# §3.4 以降。成分は有理数。配列の添字は0始まり。
REPORT = (F(1, 10), F(1, 5), -F(1, 20), F(0))
ETA, PRIOR, RHO = F(1, 1000), F(2), F(1, 6)
DIAGNOSTIC = F(6163, 10000)
KERNEL_TABLE = ((16392061235604, 21915587198292), (1937004792, 2044928333),
                (484835270, 513169188), (215576176, 230039366))


KERNEL_BOXES = tuple((F(l, SCALE), F(u, SCALE)) for l, u in KERNEL_TABLE)


def four_entries():
    integral = enclose_kernel([k * SPACING for k in range(4)])
    entries = tuple(integral[k * SPACING] for k in range(4))
    check(entries == KERNEL_BOXES,
          "計算した核の区間とLeanの整数表が一致しない")
    check(all(0 <= l <= u <= F(1, 1024 * k**2)
              for k, (l, u) in enumerate(entries[1:], 1)), "非対角成分の解析上限")
    return entries


def box(entries, distance):
    return entries[distance] if distance < len(entries) else (F(0), F(1, 1024 * distance**2))


def middle(interval):
    return sum(interval) / 2


def width(interval):
    return (interval[1] - interval[0]) / 2


def dot(row, vector):
    return sum((entry * value for entry, value in zip(row, vector)), F(0))


def apply_matrix(matrix, state):
    return tuple(dot(row, state) for row in matrix)


def product_interval(a, b):
    endpoints = [s * t for s in a for t in b]
    return min(endpoints), max(endpoints)


def row_interval(entries, i, report, noise, intervals):
    """外部から与えた他成分の区間を使う。対角は厳密に正。"""
    lo, hi = report - noise, report + noise
    d_lo, d_hi = entries[0]
    check(noise >= 0 and 0 < d_lo <= d_hi, "誤差半径または対角区間が不正")
    for j, interval in enumerate(intervals):
        if j != i:
            a, b = product_interval(box(entries, abs(i - j)), interval)
            lo -= b
            hi -= a
    return product_interval((lo, hi), (1 / d_hi, 1 / d_lo))


def sweep(entries, observations, noise, state_bound, size, count):
    """同期更新。None は交差の空性により矛盾が証明された場合のみ。"""
    check(state_bound >= 0 and noise >= 0 and size > 0 and count >= 0 and
          all(0 <= i < size for i in observations), "観測または事前条件が不正")
    intervals = [(-state_bound, state_bound)] * size
    for _ in range(count):
        refined = intervals.copy()
        for i, y in observations.items():
            a, b = row_interval(entries, i, y, noise, intervals)
            lo, hi = intervals[i]
            refined[i] = max(lo, a), min(hi, b)
            if refined[i][0] > refined[i][1]:
                return None
        intervals = refined
    return intervals


def sample_matrix(entries, size, select):
    return tuple(tuple(select(box(entries, abs(i - j)), i, j) for j in range(size))
                 for i in range(size))


def compatible(entries, matrix, state, observations, noise, prior):
    """有理区間モデルの証人。撤回した行のデータは引数に含めない。"""
    n = len(state)
    if n == 0 or len(matrix) != n or noise < 0 or any(len(r) != n for r in matrix):
        return False
    if prior is not None and max(map(abs, state)) > prior:
        return False
    for i, row in enumerate(matrix):
        for j, v in enumerate(row):
            l, u = box(entries, abs(i - j))
            if not l <= v <= u:
                return False
    return all(0 <= i < n and abs(y - dot(matrix[i], state)) <= noise
               for i, y in observations.items())


def midpoint_witness(entries, observations, size=4):
    # 取得した行だけに対応する主小行列を解く。残りの状態座標は0に固定。
    matrix = sample_matrix(entries, size, lambda interval, i, j: middle(interval))
    ids = sorted(observations)
    coeff = solve_linear([[matrix[i][j] for j in ids] for i in ids],
                         [observations[i] for i in ids])
    state = [F(0)] * size
    for i, value in zip(ids, coeff):
        state[i] = value
    return matrix, tuple(state)


@dataclass(frozen=True)
class ObservationScope:
    subject: str = 'four-pulse/0'
    action: str = 'additional-review'
    rule: str = 'x0>6163/10000-v1'
    unit: str = 'pulse-coefficient'
    generation: int = 0
    valid_through: int = 0
    kernel: str = 'beacon-128-interval-v1'
    error_model: str = 'independent-absolute-1/1000-v1'
    prior: str = 'independent-Xbound-2-v1'
    correlation_model: str = 'entry-box-v1'
    calibration: str = 'four-pulse-cal-v1'
    row0_source: str = 'O0/g0'
    row1_source: str = 'O1/g0'
    prior_source: str = 'Xbound/g0'
    state_bound: F = PRIOR
    noise_radius: F = ETA


@dataclass(frozen=True)
class OmissionEvidence:
    scope: ObservationScope
    dependencies: tuple
    observations: tuple
    method: str
    lower: F
    upper: F
    margin: F


def generate_omission(entries, reports, scope):
    """固定した2行・閾値・独立のX根拠。手法は0,1を同期更新し次に0を更新。"""
    if any(i not in reports for i in (0, 1)):
        return 'HOLD', None
    y = {i: reports[i] for i in (0, 1)}
    first = sweep(entries, y, ETA, PRIOR, 4, 1)
    if first is None:
        return 'INVALID', None
    l0, u0 = row_interval(entries, 0, y[0], ETA, first)
    lower, upper = max(first[0][0], l0), min(first[0][1], u0)
    if lower > upper:
        return 'INVALID', None
    matrix, state = midpoint_witness(entries, y)
    if not compatible(entries, matrix, state, y, ETA, PRIOR):
        return 'HOLD', None  # この証人の失敗だけでは空性を証明できない。
    evidence = OmissionEvidence(scope, ('O0', 'O1', 'Xbound'), tuple(sorted(y.items())),
                                'synchronous-01-then-0', lower, upper, DIAGNOSTIC - upper)
    return review_status(lower, upper, DIAGNOSTIC), evidence


def threshold_witnesses(entries, reports):
    """共通の区間内行列M*と、同じ単独報告に整合する閾値両側の状態。"""
    matrix = sample_matrix(entries, 4, lambda bound, i, j: bound[0] if i == j else bound[1])
    d = matrix[0][0]
    pairs = []
    for i in range(4):
        if i == 0:
            cross = PRIOR * sum(matrix[0][1:])
            pair = [((reports[0] + cross + sign * ETA) / d, -PRIOR, -PRIOR, -PRIOR)
                    for sign in (-1, 1)]
        else:
            pair = []
            for x0 in (F(0), F(1)):
                x = [x0, F(0), F(0), F(0)]
                x[i] = (reports[i] - matrix[i][0] * x0) / d
                pair.append(tuple(x))
        check(pair[0][0] <= DIAGNOSTIC < pair[1][0] and all(
            compatible(entries, matrix, x, {i: reports[i]}, ETA, PRIOR) for x in pair),
            f"観測{i}の逆判定証人")
        pairs.append(tuple(pair))
    return matrix, pairs


def band_budget(entries, radius):
    check(radius >= 0, "負の窓半径")
    tail = F(1, 256) if radius == 0 else F(1, 512 * radius)
    return width(entries[0]) + 2 * sum(width(box(entries, k)) for k in range(1, radius + 1)) + tail


def multiply_band(row, size, radius, entries, counts=None):
    """疎な行ベクトルと A_R の積。対角は厳密に0。"""
    d = middle(entries[0])
    result = defaultdict(F)
    for i, a in row.items():
        for j in range(max(0, i - radius), min(size, i + radius + 1)):
            if i != j:
                if counts is not None:
                    counts["帯行列の非対角項の積算回数"] += 1
                result[j] -= a * middle(box(entries, abs(i - j))) / d
    return {j: value for j, value in result.items() if value}


def local_coefficients(size, target, radius, steps, entries, counts=None):
    """返すのは λ と e_j−λH_R。全行列・全次元配列を作らない。"""
    check(0 <= target < size and radius >= 0 and steps >= 0, "局所証明書の添字")
    d = middle(entries[0])
    w = {target: F(1)}
    coeff = defaultdict(F)
    for _ in range(steps):
        for i, weight in w.items():
            coeff[i] += weight / d
        w = multiply_band(w, size, radius, entries, counts)
    coeff = {j: value for j, value in coeff.items() if value}
    # 独立に e_j−λH_R=e_j−dλ+dλA_R を再構成し、望遠鏡恒等式を検算。
    r = defaultdict(F, {target: F(1)})
    for i, value in coeff.items():
        r[i] -= d * value
    for i, value in multiply_band(coeff, size, radius, entries, counts).items():
        r[i] += d * value
    residual = {j: value for j, value in r.items() if value}
    check(residual == w, "局所残余の恒等式")
    check(all(abs(i - target) <= (steps - 1) * radius for i in coeff) and
          all(abs(i - target) <= steps * radius for i in residual), "局所支持")
    return coeff, residual


def l1(row):
    return sum(map(abs, row.values()), F(0))


def error_bound(rho, initial, forcing, steps):
    check(0 <= rho < 1 and initial >= 0 and forcing >= 0 and steps >= 0, "収縮評価の仮定")
    return initial * rho**steps + forcing * sum((rho**k for k in range(steps)), F(0))


def local_enclosure(coeff, residual, reports, radii, prior, delta):
    check(prior >= 0 and delta >= 0 and all(radii[i] >= 0 for i in coeff), "負の誤差予算")
    center = sum((c * reports[i] for i, c in coeff.items()), F(0))
    error = prior * (l1(residual) + delta * l1(coeff))
    error += sum((abs(c) * radii[i] for i, c in coeff.items()), F(0))
    return center - error, center + error, error


@dataclass(frozen=True)
class LocalDesign:
    size: int
    target: int
    radius: int
    steps: int
    kernel_id: str
    prior_source: str
    error_model: str


@dataclass(frozen=True)
class LocalCertificate:
    design: LocalDesign
    state_bound: F
    readings: tuple  # 取得行・報告・各誤差半径を同じ順で束縛。
    lower: F
    upper: F


def generate_local_certificate(design, entries, state_bound, reports, radii):
    """受領者のモデル・独立な事前上界・使用行の原本から条件付き数値区間を再生。"""
    check(entries == KERNEL_BOXES and design.kernel_id == 'beacon-128-interval-v1' and
          design.prior_source and design.error_model, '局所証明書の根拠またはモデル')
    check(isinstance(state_bound, (F, int)) and state_bound >= 0, '独立した有理数の上界')
    coeff, residual = local_coefficients(design.size, design.target, design.radius,
                                         design.steps, entries)
    check(all(i in reports and i in radii and isinstance(reports[i], (F, int)) and
              isinstance(radii[i], (F, int)) for i in coeff), '使用行の原本と有理誤差半径')
    delta = band_budget(entries, design.radius)
    lower, upper, _ = local_enclosure(coeff, residual, reports, radii, state_bound, delta)
    records = tuple((i, reports[i], radii[i]) for i in sorted(coeff))
    return LocalCertificate(design, state_bound, records, lower, upper)


def verify_local_certificate(received, expected, entries, state_bound, reports, radii):
    # expected とデータは受領側で確認済み。提出された λ、残余、Δ を入力にしない。
    try:
        reproduced = generate_local_certificate(expected, entries, state_bound, reports, radii)
    except ValueError:
        return False
    return reproduced == received


def check_local_replay(entries):
    design = LocalDesign(100, 50, 1, 3, 'beacon-128-interval-v1', 'Xbound/g0', 'local-eta/v1')
    reports = {i: F(i - 50, 100) for i in range(48, 53)}
    radii = {i: F(i, 50000) for i in reports}
    cert = generate_local_certificate(design, entries, PRIOR, reports, radii)
    check({i for i, _, _ in cert.readings} == set(reports) and
          verify_local_certificate(cert, design, entries, PRIOR, {**reports, 0: -100}, radii),
          '疎な証明書の使用行と支持外の独立性')
    for fake in (replace(cert, upper=cert.upper - ETA), replace(cert, readings=cert.readings[1:])):
        check(not verify_local_certificate(fake, design, entries, PRIOR, reports, radii), '疎な証明書の改変')
    check(not verify_local_certificate(cert, design, entries, PRIOR, {}, radii) and
          not verify_local_certificate(cert, design, entries, PRIOR, reports, {}) and
          not verify_local_certificate(cert, design, entries, PRIOR, reports, {**radii, 49: ETA}) and
          not verify_local_certificate(cert, design, entries, PRIOR + 1, reports, radii) and
          not verify_local_certificate(cert, replace(design, target=49), entries, PRIOR, reports, radii),
          '局所証拠の対象・依存・取得条件')


def check_spatial_temporal(entries):
    rng = Random(20261203)
    d = middle(entries[0])
    ratio = (width(entries[0]) + F(1, 256)) / d
    check(ratio == F(788096995336, 4788456054237) < RHO, "Beaconの収縮余裕")
    static_cases = 0
    for n in (1, 2, 4, 9, 17):
        for radius, steps in product(range(4), range(1, 5)):
            delta = band_budget(entries, radius)
            bound = error_bound(RHO, PRIOR, (PRIOR * delta + ETA) / d, steps)
            for j in sorted({0, n // 2, n - 1}):
                coeff, residual = local_coefficients(n, j, radius, steps, entries)
                for _ in range(3):
                    matrix = sample_matrix(entries, n, lambda b, i, k: rng.choice(b))
                    for i, row in enumerate(matrix):
                        h = [middle(box(entries, abs(i - t))) if abs(i - t) <= radius else F(0)
                             for t in range(n)]
                        true_norm = sum(abs(F(i == t) - m / d) for t, m in enumerate(row))
                        band_norm = sum(abs(F(i == t) - m / d) for t, m in enumerate(h))
                        check(max(true_norm, band_norm) <= ratio and
                              sum(abs(a - b) for a, b in zip(row, h)) <= delta, "行和予算")
                    x = [F(rng.randint(-8, 8), 4) for _ in range(n)]
                    y = {i: dot(matrix[i], x) + rng.choice((-ETA, ETA)) for i in coeff}
                    lo, hi, actual = local_enclosure(coeff, residual, y, dict.fromkeys(y, ETA),
                                                     PRIOR, delta)
                    check(lo <= x[j] <= hi and actual <= bound, "静的な残余評価")
                    static_cases += 1
    check(static_cases == 576, "静的検査件数")
    supports = {}
    operations = {}
    for n in (100, 10000, 1000000):
        counts = {"帯行列の非対角項の積算回数": 0}
        coeff, residual = local_coefficients(n, n // 2, 3, 4, entries, counts)
        stored = list(coeff.values()) + list(residual.values())
        counts["λ・残余の既約分子の最大ビット長"] = max(abs(x.numerator).bit_length() for x in stored)
        counts["λ・残余の既約分母の最大ビット長"] = max(x.denominator.bit_length() for x in stored)
        operations[n] = counts
        check(len(coeff) == 19 and len(residual) <= 25, "大規模モデルの疎な局所支持")
        supports[n] = len(coeff)

    dynamic_steps = 0
    zeta = F(1, 1000)  # 入力uとその報告vの誤差（状態単位）
    rng = Random(20261203)
    for n, radius, _ in product((2, 4, 9), (0, 1, 3), range(4)):
        matrix = sample_matrix(entries, n, lambda b, i, j: rng.choice(b))
        delta = band_budget(entries, radius)
        x = [F(rng.randint(-8, 8), 4) for _ in range(n)]
        nominal = [F(0)] * n
        measured_inputs = []
        target = n // 2
        for steps in range(1, 6):
            u = [F(rng.randint(-4, 4), 8) for _ in range(n)]
            v = [a + rng.choice((-zeta, zeta)) for a in u]
            measured_inputs.append(v)
            check(max(map(abs, u)) <= (1 - RHO) * PRIOR, "入力の不変性条件")
            x = [a - mx / d + b for a, mx, b in zip(x, apply_matrix(matrix, x), u)]
            nominal = [sum((w * nominal[j] for j, w in
                            multiply_band({i: F(1)}, n, radius, entries).items()), F(0)) + v[i]
                       for i in range(n)]
            w = {target: F(1)}
            local = F(0)
            count = 0
            for k, vec in enumerate(reversed(measured_inputs)):
                check(all(abs(i - target) <= k * radius for i in w), "入力の時空間支持")
                count += len(w)
                local += sum((weight * vec[i] for i, weight in w.items()), F(0))
                w = multiply_band(w, n, radius, entries)
            check(local == nominal[target] and count <= steps + radius * steps * (steps - 1),
                  "局所入力から名目軌道を再現")
            bound = error_bound(RHO, PRIOR, PRIOR * delta / d + zeta, steps)
            check(max(map(abs, x)) <= PRIOR and
                  max(abs(a - b) for a, b in zip(x, nominal)) <= bound, "動的な残余評価")
            dynamic_steps += 1
    check(dynamic_steps == 180, "力学系検査件数")
    return static_cases, dynamic_steps, supports, operations


def inverse_row_interval(entries, rows, observations):
    """選択行の中点主小行列を用いた目的量推定。全行列の残余と区間幅を計上。"""
    mid = sample_matrix(entries, 4, lambda b, i, j: middle(b))
    # 対称なので部分行列の転置と同じ。対象が含まれない場合にも残余が残る。
    weights = solve_linear([[mid[i][j] for i in rows] for j in rows],
                           [F(j == 0) for j in rows])
    residual = sum(abs(F(j == 0) - sum(w * mid[i][j] for w, i in zip(weights, rows)))
                   for j in range(4))
    uncertainty = sum(abs(w) * sum(width(box(entries, abs(i - j))) for j in range(4))
                      for w, i in zip(weights, rows))
    error = PRIOR * (residual + uncertainty) + ETA * sum(map(abs, weights))
    center = dot(weights, [observations[i] for i in rows])
    return max(-PRIOR, center - error), min(PRIOR, center + error)


def choose_from_menu(candidates, tolerance, rho, initial):
    """事前誤差目標（≤）を満たす有限メニュー内の最小コスト。未取得報告を読まない。"""
    check(0 <= rho < 1 and initial >= 0, "設計モデルの仮定")
    if tolerance < 0:
        return None
    feasible = []
    for cost, steps, forcing in candidates:
        check(cost >= 0, "負の取得費用")
        if error_bound(rho, initial, forcing, steps) <= tolerance:
            feasible.append((cost, steps, forcing))
    return min(feasible, default=None)


def reversal_pairs(cases, verdict):
    # 入力は有限の一意な事例ID。順序付きの異判定対、集合が重複を除く。
    return {(x, y) for x in cases for y in cases if verdict(x) != verdict(y)}


def check_beacon_menu(entries):
    # 固定誤差・中央1目的。各候補が実際に取得する非零係数の行を単位費用とする。
    menu = {}
    for radius, steps in product(range(4), range(1, 5)):
        coeff, _ = local_coefficients(100, 50, radius, steps, entries)
        forcing = (PRIOR * band_budget(entries, radius) + ETA) / middle(entries[0])
        menu[len(coeff), steps, forcing] = radius
    tolerance = F(38, 100)
    chosen = choose_from_menu(menu, tolerance, RHO, PRIOR)
    check(chosen is not None, "事前設計の候補なし")
    cost, steps, forcing = chosen
    radius = menu[chosen]
    check(len(menu) == 16 and (radius, steps, cost) == (1, 4, 7), "実観測メニューの最小費用")
    return {'候補数': len(menu), '許容誤差': str(tolerance), '半径': radius, '反復数': steps,
            '取得行数': cost, '事前誤差上界': str(error_bound(RHO, PRIOR, forcing, steps))}


def check_stopping():
    candidates = [(1, 1, F(1, 4)), (2, 2, F(1, 4)), (5, 4, F(1, 4))]
    check(choose_from_menu(candidates, F(1, 2), RHO, F(2)) == candidates[1], "メニュー最小")
    check(choose_from_menu([], F(1), RHO, F(2)) is None and
          choose_from_menu(candidates, F(-1), RHO, F(2)) is None and
          choose_from_menu(candidates, F(0), RHO, F(2)) is None, "候補なし/非正の許容誤差")
    check(error_bound(F(0), PRIOR, F(0), 0) == PRIOR and
          choose_from_menu([(1, 1, F(0))], F(0), F(0), PRIOR) == (1, 1, F(0)), "ゼロ誤差")
    # X=F_Rなら一定、X<F_Rなら増える。単調減少は設計器の前提にしない。
    check(error_bound(RHO, PRIOR, (1 - RHO) * PRIOR, 3) == PRIOR and
          error_bound(RHO, PRIOR, PRIOR, 3) > error_bound(RHO, PRIOR, PRIOR, 2), "誤差床")
    cases = list(product((0, 1), repeat=2))
    verdict = lambda p: p[0] != p[1]
    full = reversal_pairs(cases, verdict)
    ranks = []
    for x in cases:
        first = [z for z in cases if z[0] == x[0]]
        both = [z for z in first if z[1] == x[1]]
        smaller = reversal_pairs(first, verdict)
        last = reversal_pairs(both, verdict)
        check(last < smaller < full and both and len({verdict(z) for z in both}) == 1,
              "全報告で反転対が真に減少")
        ranks.append((len(full), len(smaller), len(last)))
    check(len(set(ranks)) == 1 and ranks[0] == (8, 2, 0) and
          len(reversal_pairs(cases, verdict)) == len(full), "情報のない観測は進まない")
    return ranks[0]


def check_cases(entries, baseline_interval):
    outcomes = {}
    reports = dict(enumerate(REPORT))
    scope = ObservationScope()
    one = sweep(entries, {0: REPORT[0]}, ETA, PRIOR, 4, 1)[0]
    check(one == (F(4947211863113, 10957793599146), F(5052788136887, 8196030617802)),
          "1観測の厳密区間")
    rough = product_interval((REPORT[0] - ETA - PRIOR / 256, REPORT[0] + ETA + PRIOR / 256),
                             (1 / entries[0][1], 1 / entries[0][0]))
    check(review_status(*rough, F(4, 5)) == '非適用', "任意Nの1観測")
    decision, evidence = generate_omission(entries, {0: REPORT[0], 1: REPORT[1]}, scope)
    two = evidence.lower, evidence.upper
    check(two == (F(40553979726753585460861001, 89810411842155391519597092),
                  F(4611280788402043350270089, 7484200986846282626633091)) and
          decision == '非適用' and two[1] < DIAGNOSTIC < one[1], "2観測の厳密区間")
    check((two[0] * 10**6).__floor__() == 451550 and (two[1] * 10**6).__ceil__() == 616136,
          "百万分の一単位の外向き丸め")
    first = sweep(entries, {0: REPORT[0], 1: REPORT[1]}, ETA, PRIOR, 4, 1)
    check(first[1] == (F(4972698487073, 5478896799573), F(5027301512927, 4098015308901)),
          "同期した行1の区間")
    # 支持外の値を変えても、生成・再検算される依存と証拠は同一。
    check(generate_omission(entries, {**reports, 2: 10**6, 3: -10**6}, scope)[1] == evidence,
          "未取得の行の再利用")
    matrix, state = midpoint_witness(entries, reports)
    check(compatible(entries, matrix, state, reports, ETA, PRIOR), "全報告の非空性")
    check(not compatible(entries, matrix, state, {0: REPORT[0] + 2 * ETA}, ETA, PRIOR), "雑音逸脱")
    fixed_vertices = []
    for noise in product((-ETA, ETA), repeat=4):
        vertex = solve_linear(matrix, [y - e for y, e in zip(REPORT, noise)])
        check(compatible(entries, matrix, vertex, reports, ETA, PRIOR), "固定Mの誤差箱の頂点")
        fixed_vertices.append(vertex[0])
    fixed = min(fixed_vertices), max(fixed_vertices)
    sides = [solve_linear(matrix, [REPORT[0] + sign * ETA, *REPORT[1:]]) for sign in (-1, 1)]
    check(all(compatible(entries, matrix, side, reports, ETA, PRIOR) for side in sides) and
          sides[0][0] <= state[0] < sides[1][0], "全観測で不可識別な二状態")
    extreme, pairs = threshold_witnesses(entries, REPORT)
    check(all(compatible(entries, extreme, x, {}, ETA, PRIOR) for x in pairs[0]), "0観測の反例")
    check(generate_omission(entries, {0: 3, 1: 1}, scope) == ('INVALID', None), "観測の真の矛盾")
    # 別の行列で実現する報告。中点証人がXを超えてもINVALIDにはしない。
    another = sample_matrix(entries, 4, lambda b, i, j: b[1])
    other_state = (PRIOR, 0, 0, 0)
    other_reports = {i: dot(another[i], other_state) for i in (0, 1)}
    check(compatible(entries, another, other_state, other_reports, ETA, PRIOR) and
          generate_omission(entries, other_reports, scope) == ('HOLD', None), "非空性未確認")
    check(review_status(1, 2, 2) == '非適用' and review_status(1, 2, 1) == '保留', "閾値等号")
    check(product_interval((-3, -2), (-1, 2)) == (-6, 3), "符号を含む区間積")
    for invalid in (lambda: error_bound(F(1), PRIOR, ETA, 1),
                    lambda: error_bound(F(-1), PRIOR, ETA, 1),
                    lambda: row_interval(((F(0), F(1)),), 0, F(0), ETA, [(F(-1), F(1))])):
        try:
            invalid()
        except ValueError:
            continue
        raise ValueError("適用条件の違反が検出されない")
    coeff, r = local_coefficients(1, 0, 0, 1, entries)
    y = {0: entries[0][0] * PRIOR}
    # 窓内の幅を捨てるとN=1・雑音なしでも破綻する。
    lo, hi, _ = local_enclosure(coeff, r, y, {0: F(0)}, PRIOR, F(0))
    check(not lo <= PRIOR <= hi and
          local_enclosure(coeff, r, y, {0: F(0)}, PRIOR, width(entries[0]))[1] == PRIOR,
          "窓内の不確かさが必要")
    check(local_enclosure(*local_coefficients(4, 0, 0, 0, entries), {}, {}, PRIOR,
                          band_budget(entries, 0)) == (-PRIOR, PRIOR, PRIOR), "n=0の初期上界")
    # 同一条件・事後に取得した固定部分集合。費用単位は一意な観測行数。
    comparisons = {'4行・既存逆計算': baseline_interval, '1行・区間法': one,
                   '2行・区間法': two, '4行・区間法3回': sweep(entries, reports, ETA, PRIOR, 4, 3)[0]}
    for ids in ((0,), (0, 1), (0, 1, 2, 3)):
        comparisons[f'{len(ids)}行・中点逆の目的量推定'] = inverse_row_interval(entries, ids, reports)
    levels = (F(4, 5), F(3, 5), F(1, 4), DIAGNOSTIC)
    for method, interval in comparisons.items():
        decisions = [review_status(*interval, b) for b in levels]
        outcomes[method] = {'区間': [str(x) for x in interval], '判定': decisions,
                            '固定4閾値での保留数': decisions.count('保留')}
    check(outcomes['1行・区間法']['判定'] == ['非適用', '保留', '適用', '保留'], "一観測の判定")
    check_local_replay(entries)
    static, dynamic, large, operations = check_spatial_temporal(entries)
    acquisition = {}
    for b in levels:
        acquired = {}
        for i in (0, 1):
            acquired[i] = reports[i]
            witness_matrix, witness_state = midpoint_witness(entries, acquired)
            check(compatible(entries, witness_matrix, witness_state, acquired, ETA, PRIOR),
                  "追加取得時の非空性")
            interval = sweep(entries, acquired, ETA, PRIOR, 4, 1 + i)[0]
            if review_status(*interval, b) != "保留":
                break
        acquisition[str(b)] = list(acquired)
    check([len(x) for x in acquisition.values()] == [1, 2, 1, 2], "累積取得コスト")
    return {'事前状態上界': str(PRIOR), '単位コストの最小固定観測数（診断閾値）': 2,
            '診断閾値': str(DIAGNOSTIC), '比較の閾値順': list(map(str, levels)),
            '不確定Mの同条件比較': outcomes, '任意Nの1行区間': list(map(str, rough)),
            '固定中点行列の4行16頂点範囲': list(map(str, fixed)),
            '4報告共通の反転閾値': str(state[0]), '静的残余の検算件数': static,
            '動的残余の検算ステップ数': dynamic, 'R=3,n=4の観測支持点数': large,
            'R=3,n=4の事前誤差上界': str(error_bound(RHO, PRIOR,
                (PRIOR * band_budget(entries, 3) + ETA) / middle(entries[0]), 4)),
            '有限例の順序付き反転対rank': check_stopping(),
            '事前設計N=100,j=50,固定η・同一行単価の帯行列メニュー': check_beacon_menu(entries),
            'R=3,n=4の係数生成と残余再生（校正・取得・一般整数計算を除く）': operations,
            '0を取得し保留なら1を追加する方策の累積実取得行': acquisition}


def main():
    mass, rejected, diagonal, cross_row, uniform_margin = analytic_bounds()
    y, noise = REPORT, ETA
    n = len(y)
    local_entries = four_entries()
    entries = {k * SPACING: entry for k, entry in enumerate(local_entries)}
    check(entries[0][0] >= diagonal, "核積分と解析的下限に不一致")
    for k in range(1, n):
        check(entries[k * SPACING][1] <= F(1, 1024 * k**2), "窓外の上限に不一致")
    bounds = [[entries[abs(i - j) * SPACING] for j in range(n)] for i in range(n)]
    margin, lo, hi = enclose_first_coefficient(bounds, y, noise)
    check(margin == F(65549832839, 400000000000) and margin > uniform_margin,
          "4係数の下限に不一致")
    # 同じ一様パルス p と観測位置について、有限台の三角窓だけなら
    # 非対角は0。対角は 2∫[-1/4,1/4] (1-|s|)ds（p の密度は2）。
    half_pulse = F(1, 4)
    triangle_diagonal = 2 * (triangular_cdf(half_pulse) - triangular_cdf(-half_pulse))
    check(SPACING > 1 + half_pulse, "比較窓の台が隣のパルスまで届く")
    smooth_row_upper = F(1, 2) + cross_row
    check(smooth_row_upper < triangle_diagonal == F(7, 8),
          "同じ有限パルスに対する窓の比較に不一致")
    decisions = {str(b): review_status(lo, hi, b) for b in (F(4, 5), F(3, 5), F(1, 4))}
    check(list(decisions.values()) == ["非適用", "保留", "適用"], "規則境界の判定に不一致")
    results = {
        "λ=2でのGreen関数の積分": str(mass),
        "原著(3.7)の反例での右辺の下界と真の核上界": [str(rejected), "1/2"],
        "任意の有限パルス数に共通の対角下限・行混入上限・差": list(
            map(str, (diagonal, cross_row, uniform_margin))),
        "4係数の対角優位下限": str(margin),
        "平滑化核の行和上界・三角窓単独の正確な識別下限": [
            str(smooth_row_upper), str(triangle_diagonal)],
        "第1係数の包含（有理数）": [str(lo), str(hi)],
        "第1係数の包含（表示用丸め）": [format(float(lo), ".10f"), format(float(hi), ".10f")],
        "追加審査の規則境界ごとの判定": decisions,
        "局所観測と有限閉包": check_cases(local_entries, (lo, hi)),
        "責任に関する有限反例": responsibility_witnesses(decisions["4/5"]),
    }
    print(json.dumps(results, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
