#!/usr/bin/env python3
"""③　Beacon観測の保証余裕と、責任の問いによる厳密な細分を検算する。

実行例    python3 verify_beacon_evidence.py
必要環境  Python 3.9 以降の標準ライブラリ。入力不要。結果は標準出力へ。

三角窓・Laplace核・Poisson核の各パラメータは1。間隔128の4個の
一様パルスを観測する。核の積分、区間線形系、閾値の各判定は有理数で
計算する。最後に、同じ数値証拠を持つ8個の仮想履歴を全数検査する。
この結果の範囲は明記した信号・誤差・規則・観測項目である。
"""

from collections import defaultdict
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


def main():
    mass, rejected, diagonal, cross_row, uniform_margin = analytic_bounds()
    y = [F(1, 10), F(1, 5), -F(1, 20), F(0)]
    noise = F(1, 1000)
    n = len(y)
    entries = enclose_kernel([k * SPACING for k in range(n)])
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
        "責任に関する有限反例": responsibility_witnesses(decisions["4/5"]),
    }
    print(json.dumps(results, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
