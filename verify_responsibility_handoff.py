#!/usr/bin/env python3
"""責任OSの比較定理を有限モデルで検算する。実行方法: python3 verify_responsibility_handoff.py

Python 3.9 以上、標準ライブラリのみ。外部入力やファイルへの書き込みはない。
負荷と閾値は 1/4 を単位とする整数。丸め誤差は生じない。

verify_beacon_evidence.py の観測 y=(1/10,1/5,−1/20,0)、誤差半径1/1000で得られる x₁ の
有理外包 [339/1000,705/1000] で既存例を再現する。2行の省略証拠は同じディレクトリの
観測生成関数を呼び、依存する生の報告から受領側で再計算する。
二主体の加法モデルは共有キーで正確に結合できる。証拠の失効は
禁止されていた可能事例を復活させる。失効だけで実際の違反を認定することはない。
判定の肯定は全可能事例での裏付けを要し、無事例は別の結果として扱う。
権限・実行・効果・未解決義務は、同一対象・時点への対応を確認済みの入力とする。
資源の三条件は ADIC 提供明細書の請求項17–18に対応。再検査未了も保留とする
のは本モデルの運用規則である。出願の法的評価、実機試験、PC²その他の製品の
性能比較は実施していない。一般の max-plus による再構成を正の対照とする。
"""
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import combinations, product
from math import comb
import sys

# 直接実行時にもチェックアウトへ .pyc を残さない。呼び出し元の設定は戻す。
_bytecode_setting = sys.dont_write_bytecode
try:
    sys.dont_write_bytecode = True
    from verify_beacon_evidence import (DIAGNOSTIC, ETA, KERNEL_BOXES, PRIOR, REPORT,
                                        ObservationScope, compatible, dot, four_entries,
                                        generate_omission, midpoint_witness, review_status,
                                        sample_matrix, solve_linear, sweep)
finally:
    sys.dont_write_bytecode = _bytecode_setting


@dataclass(frozen=True)
class Row:
    key: int
    load: int
    requires_withdrawal: bool = False


@dataclass(frozen=True)
class Facts:
    attributed: bool
    authorized_at_action: bool
    execution_record: bool
    effect_record: bool
    open_obligation: bool


@dataclass(frozen=True)
class Boundary:
    epoch_changed: bool
    linked_resource: bool
    scope_changed: bool
    resource_check: str  # PASS, FAIL, or PENDING (new boundary)

    def requires_recheck(self):
        return self.epoch_changed and self.linked_resource and self.scope_changed


KEYS = (0, 1, 2, 3)
# 核の積分と行列の区間検証はverify_beacon_evidence.py。本ファイルの入力はそこで証明された外包。
OBSERVED_LOWER = Fraction(339, 1000)
OBSERVED_UPPER = Fraction(705, 1000)
KEY_ONE_THRESHOLD = Fraction(4, 5)


def make_left(lower, upper, high_keys=(1,)):
    """橋渡しの仮定。指定キーの許容域は (4/5,1]、他のキーの x₁ は無制約。
    失効とは c を支える観測制約を撤回して基礎モデルへ戻る操作。k=1,x₁=1
    はそのモデルの証人である。単に証明書を読めない事態とは区別される。
    """
    if lower > upper:
        raise ValueError("観測が矛盾している")
    high_compatible = upper > KEY_ONE_THRESHOLD and lower <= 1
    return tuple(Row(key, load, key in high_keys and not high_compatible)
                 for key, load in enumerate((0, 2, 0, 0)))


LEFT = make_left(OBSERVED_LOWER, OBSERVED_UPPER)
CLEAN = Facts(True, True, True, True, False)
OLD = Boundary(False, True, True, "PENDING")
NO_CASE = "no-compatible-case"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def profile(high_keys):
    return tuple(Row(k, 2 if k in high_keys else 0) for k in KEYS)


def direct_totals(right, withdrawn, selected):
    """参照計算。両主体の生の事例を対にし、同じキーの対で直接判定する。"""
    return [a.load + b.load for a in LEFT for b in right
            if a.key == b.key and a.key in selected
            and (withdrawn or not (a.requires_withdrawal or b.requires_withdrawal))]


def local_table(rows):
    """キーと失効条件ごとに、局所保証に必要な最大寄与だけを保持する。"""
    table = {}
    for row in rows:
        index = (row.key, row.requires_withdrawal)
        if index not in table or row.load > table[index]:
            table[index] = row.load
    return table


def active_maxima(table, withdrawn):
    active = {}
    for (key, needs_withdrawal), value in table.items():
        if needs_withdrawal and not withdrawn:
            continue
        if key not in active or value > active[key]:
            active[key] = value
    return active


def max_plus(left_table, right_table, withdrawn, selected):
    """既存の結合・射影で再構成。空性は数値 0 と区別する。"""
    left = active_maxima(left_table, withdrawn)
    right = active_maxima(right_table, withdrawn)
    common = left.keys() & right.keys() & set(selected)
    return max((left[key] + right[key] for key in common), default=None)


def direct_verdict(totals, threshold, facts, boundary):
    """各可能事例で規則を評価し、各段階の肯定が一様に成立するか調べる。"""
    if not totals:
        return (NO_CASE,) * 3
    outcomes = []
    for load in totals:
        adopt = facts.attributed and load <= threshold
        execute = adopt and facts.authorized_at_action
        close = (execute and facts.execution_record and facts.effect_record
                 and not facts.open_obligation)
        if boundary.epoch_changed and boundary.linked_resource and boundary.scope_changed:
            close = close and boundary.resource_check == "PASS"
        outcomes.append((adopt, execute, close))
    return tuple(all(column) for column in zip(*outcomes))


def certificate_verdict(upper, threshold, facts, boundary):
    """数値証拠と責任証拠を受領して段階ごとに適用。真は裏付けあり、偽は保留。"""
    if upper is None:
        return (NO_CASE,) * 3
    adopted = upper <= threshold and facts.attributed
    eligible = adopted and facts.authorized_at_action
    resource_ready = not boundary.requires_recheck() or boundary.resource_check == "PASS"
    complete = all((eligible, facts.execution_record, facts.effect_record,
                    not facts.open_obligation, resource_ready))
    return adopted, eligible, complete


def marginal(rows, withdrawn):
    return tuple(sorted(row.load for row in rows
                        if withdrawn or not row.requires_withdrawal))


def check_counterexample():
    plus, minus = profile({1, 2}), profile({0, 2})
    for withdrawn in (False, True):
        require(marginal(plus, withdrawn) == marginal(minus, withdrawn), "周辺量が異なる")
    now_plus, now_minus = (direct_totals(r, False, KEYS) for r in (plus, minus))
    require(set(now_plus) == set(now_minus), "失効前の全体の可能値集合が異なる")
    after = [direct_totals(r, True, KEYS) for r in (plus, minus)]
    require((max(now_plus), max(now_minus), max(after[0]), max(after[1]))
            == (2, 2, 4, 2), "反例の最大値が不正")
    require([direct_verdict(t, 3, CLEAN, OLD)[2] for t in after] == [False, True],
            "閾値3/4で区別されない")
    # 強化例。二つのキーが同じ解析条件を必要とする別の宣言済み境界。
    # 失効前の出力は、負荷の集合だけでなく結合済みのキー付き全行まで同一。
    alternate_left = make_left(OBSERVED_LOWER, OBSERVED_UPPER, high_keys=(0, 1))
    def joint_rows(right, withdrawn):
        return tuple((a.key, a.load, b.load) for a in alternate_left for b in right
                     if a.key == b.key and (withdrawn or not a.requires_withdrawal))

    current = joint_rows(plus, False)
    require(current == joint_rows(minus, False) == ((2, 0, 2), (3, 0, 0)),
            "強化例の失効前のキー付き全行に不一致")
    upper_pair = tuple(max(a + b for _, a, b in joint_rows(right, True))
                       for right in (plus, minus))
    require(upper_pair == (4, 2), "強化例で失効後の上限を分離できない")
    return tuple(str(Fraction(v, 4)) for v in (max(now_plus), max(now_minus),
                                               max(after[0]), max(after[1])))


def check_policy():
    totals = [2]  # 物理側の証拠を全ケースで同一に保つ。
    active = Boundary(True, True, True, "PASS")
    baseline = direct_verdict(totals, 3, CLEAN, active)
    require(baseline == (True, True, True), "比較の基準が不正")
    tests = [
        (replace(CLEAN, attributed=False), active, (False, False, False)),
        (replace(CLEAN, authorized_at_action=False), active, (True, False, False)),
        (replace(CLEAN, execution_record=False), active, (True, True, False)),
        (replace(CLEAN, effect_record=False), active, (True, True, False)),
        (replace(CLEAN, open_obligation=True), active, (True, True, False)),
        (CLEAN, replace(active, resource_check="FAIL"), (True, True, False)),
        (CLEAN, replace(active, resource_check="PENDING"), (True, True, False)),
    ]
    for facts, boundary, expected in tests:
        require(direct_verdict(totals, 3, facts, boundary) == expected, "責任条件の反例が不正")
    for field in ("epoch_changed", "linked_resource", "scope_changed"):
        no_trigger = replace(active, **{field: False}, resource_check="PENDING")
        require(direct_verdict(totals, 3, CLEAN, no_trigger) == baseline,
                "資源再検証の三条件が誤って適用された")


def check_lower_bound(profiles):
    # 各キーに限定した受領者は、左側の既知の寄与+1/4を閾値として、
    # 右側の寄与が0か1/2かを、失効後の確定可否だけから読み出せる。
    signatures = set()
    margins = set()
    for right in profiles:
        responses = []
        for row in LEFT:
            totals = direct_totals(right, True, (row.key,))
            responses.append(direct_verdict(totals, row.load + 1, CLEAN, OLD)[2])
        signatures.add(tuple(responses))
        margins.add(marginal(right, True))
    nclasses = len(signatures)
    require(len(margins) == 1 and nclasses == comb(4, 2), "最小分割の検算に失敗")
    # 送受双方で族・キー順序を既知とし、6種のプロファイルに番号を付ければ達成できる。
    return len(margins), nclasses, (nclasses - 1).bit_length()


def exhaust(profiles):
    selectors = [KEYS] + [(k,) for k in KEYS]
    left_table = local_table(LEFT)
    facts_list = [Facts(*bits) for bits in product((False, True), repeat=5)]
    boundaries = [Boundary(*bits, status) for bits in product((False, True), repeat=3)
                  for status in ("PASS", "FAIL", "PENDING")]
    cases = 0
    empty = 0
    for right in profiles:
        right_table = local_table(right)
        for withdrawn, selected in product((False, True), selectors):
            totals = direct_totals(right, withdrawn, selected)
            upper = max_plus(left_table, right_table, withdrawn, selected)
            require(upper == max(totals, default=None), "数値上限に不一致")
            for threshold, facts, boundary in product((1, 3), facts_list, boundaries):
                direct = direct_verdict(totals, threshold, facts, boundary)
                portable = certificate_verdict(upper, threshold, facts, boundary)
                require(direct == portable, "判定に不一致")
                cases += 1
                empty += upper is None
    return cases, empty


@dataclass(frozen=True)
class Duty:
    subject: str
    generation: int
    owner: str
    task: str


@dataclass(frozen=True)
class Handoff:
    source: Duty
    targets: frozenset
    token: str


@dataclass(frozen=True)
class End:
    source: Duty
    token: str


@dataclass(frozen=True)
class Epoch:
    number: int
    open_duties: frozenset
    handoffs: tuple = ()
    ends: tuple = ()


def advance(history, proposal, verified_handoffs, verified_ends):
    """全旧義務を被覆する移行だけを追記。入力履歴は変更しない。

    別途検証済みの規則は、旧義務ごとに引継ぎ先の集合全体・当事者を指定する。
    終了証人は旧義務と適用先世代に束縛する。引数の辞書は検証済み証拠を模す。
    法的な終了原因、義務リストの網羅性、署名の真正性はこの検査で導出しない。
    """
    previous = history[-1]
    if proposal.number != previous.number + 1:
        return None
    if any(duty.generation != proposal.number for duty in proposal.open_duties):
        return None
    accounted = set()
    for handoff in proposal.handoffs:
        source, targets = handoff.source, handoff.targets
        if source not in previous.open_duties or source in accounted:
            return None
        if not targets or not targets.issubset(proposal.open_duties):
            return None
        if any(target.subject != source.subject for target in targets):
            return None
        if verified_handoffs.get(handoff.token) != (source, targets):
            return None
        accounted.add(source)
    for end in proposal.ends:
        if end.source not in previous.open_duties or end.source in accounted:
            return None
        if verified_ends.get(end.token) != (end.source, proposal.number):
            return None
        accounted.add(end.source)
    if accounted != previous.open_duties:
        return None
    return history + (proposal,)


def check_obligation_history():
    """追加形式化。3世代で分割・統合・終了と欠損の遮断を検算。"""
    a = Duty("X", 0, "A", "検査")
    b = Duty("X", 0, "B", "認定")
    c = Duty("X", 1, "C", "両原義務の共同確認")
    d = Duty("X", 1, "D", "検査結果の独立確認")
    e = Duty("X", 2, "E", "独立確認の継続")
    ab, cd = frozenset((a, b)), frozenset((c, d))
    hand_a = Handoff(a, cd, "A-to-CD")
    hand_b = Handoff(b, frozenset((c,)), "B-to-C")
    hand_d = Handoff(d, frozenset((e,)), "D-to-E")
    close_c = End(c, "checked-C")
    routes = {item.token: (item.source, item.targets) for item in (hand_a, hand_b, hand_d)}
    endings = {close_c.token: (c, 2)}
    start = (Epoch(0, ab),)
    first = Epoch(1, cd, (hand_a, hand_b))
    second = Epoch(2, frozenset((e,)), (hand_d,), (close_c,))
    middle = advance(start, first, routes, endings)
    require(middle == (start[0], first), "分割・統合に失敗")
    full = advance(middle, second, routes, endings)
    require(full == (start[0], first, second), "正当な終了・継続に失敗")
    require(full[0].open_duties == ab and full[1].open_duties == cd
            and c in full[1].open_duties and c not in full[2].open_duties,
            "当時未解決だった義務が過去の記録から失われた")
    require(full[1].handoffs == (hand_a, hand_b) and full[2].ends == (close_c,),
            "後から承継・終了の根拠を追跡できない")

    partial = replace(hand_a, targets=frozenset((c,)))
    wrong_owner = replace(d, owner="別の担当者")
    wrong_subject = replace(d, subject="Y")

    def altered_target(target):
        new_targets = frozenset((c, target))
        route = replace(hand_a, targets=new_targets)
        return Epoch(1, new_targets, (route, hand_b))

    invalid = [
        ("旧義務Bを黙示脱落", start, replace(first, handoffs=(hand_a,))),
        ("分割先の一部を省略", start, replace(first, handoffs=(partial, hand_b))),
        ("受取権限を持たない責任者", start, altered_target(wrong_owner)),
        ("対象の不一致", start, altered_target(wrong_subject)),
        ("引継ぎ先が未登録", start, replace(first, open_duties=frozenset((c,)))),
        ("古い世代の移行を再利用", middle, first),
        ("過去世代の義務を新世代に混入", middle, replace(second, open_duties=cd)),
        ("終了の理由だけを提示", middle, replace(second, ends=(End(c, "対応済み"),))),
        ("真正な終了証人を別義務へ流用", middle,
         replace(second, handoffs=(), ends=(close_c, End(d, "checked-C")))),
    ]
    for label, history, proposed in invalid:
        require(advance(history, proposed, routes, endings) is None, label)
    require(start == (Epoch(0, ab),) and middle == (start[0], first), "棄却時に履歴が変化")
    return len(full), len(invalid)


# §5 新しい2観測の省略証拠。モデル・校正・発行記録は受領者側の入力。
# 各ビットは「その制約が基礎モデルから外れた」ことを示す。
EVIDENCE_IDS = ('O0', 'O1', 'Xbound')


@dataclass(frozen=True)
class SourceRecord:
    source: str
    checked_in: int
    value: Fraction


def reference_scope(generation):
    # この例の独立な受領者台帳。世代1では残存記録の対応と鮮度を改めて確認する。
    return replace(ObservationScope(), generation=generation, valid_through=generation,
                   row0_source=f'O0/g{generation}', row1_source=f'O1/g{generation}',
                   prior_source=f'Xbound/g{generation}')


def verify_omission(received, entries, reports, scope, current_epoch):
    """発行側の上下界・依存リスト・余裕・有効の宣言を信用しない。"""
    if (received is None or received.scope != scope or scope != reference_scope(0) or
            entries != KERNEL_BOXES or
            not scope.generation <= current_epoch <= scope.valid_through):
        return 'HOLD'
    status, checked = generate_omission(entries, reports, scope)
    if checked is None:
        return status
    return status if checked == received else 'HOLD'


def high_witness(entries, observations, revoked):
    """固定M*で、撤回後も有効な生の報告・状態上界だけを用いる。"""
    matrix = sample_matrix(entries, 4, lambda b, i, j: b[0] if i == j else b[1])
    x = [Fraction(0)] * 4
    if 'O0' in revoked:
        x[0] = Fraction(1)
        if 1 in observations:
            x[1] = (observations[1] - matrix[1][0]) / matrix[1][1]
    elif 'O1' in revoked:
        x[1:] = [-PRIOR] * 3
        x[0] = (observations[0] + ETA - dot(matrix[0][1:], x[1:])) / matrix[0][0]
    elif 'Xbound' in revoked:
        x[0] = Fraction(1)
        x[1:3] = solve_linear([row[1:3] for row in matrix[:2]],
                              [observations[i] - matrix[i][0] for i in (0, 1)])
    else:
        return None
    bound = None if 'Xbound' in revoked else PRIOR
    if (DIAGNOSTIC < x[0] <= 1 and
            compatible(entries, matrix, x, observations, ETA, bound)):
        return tuple(x)
    return None


def current_keys(entries, records, revoked, evidence, scope, current_epoch):
    """発行時の記録は保存。現行資格を残存制約と証人から新たに評価する。"""
    required = set(EVIDENCE_IDS) - revoked
    generation = 1 if revoked else 0
    if (scope != reference_scope(generation) or current_epoch != generation or
            set(records) != required or not revoked.issubset(EVIDENCE_IDS) or
            entries != KERNEL_BOXES):
        return None
    sources = dict(zip(EVIDENCE_IDS, (scope.row0_source, scope.row1_source, scope.prior_source)))
    if any(record.source != sources[key] or record.checked_in != current_epoch
           for key, record in records.items()):
        return None
    bound = records['Xbound'].value if 'Xbound' in records else None
    if 'Xbound' in records and bound != scope.state_bound:
        return None
    active_reports = {i: records[key].value for i, key in enumerate(EVIDENCE_IDS[:2]) if key in records}
    if bound is not None and sweep(entries, active_reports, ETA, bound, 4, 2) is None:
        return ()  # 残存する制約だけで真の空性が証明された。
    matrix, low = midpoint_witness(entries, active_reports)
    if not (compatible(entries, matrix, low, active_reports, ETA, bound)
            and low[0] <= DIAGNOSTIC):
        return None  # 非空未確認のHOLD。空性の証明とは別。
    if not revoked:
        if verify_omission(evidence, entries, active_reports, scope, current_epoch) != '非適用':
            return None
        return (2, 3)
    if high_witness(entries, active_reports, revoked) is None:
        return None
    return KEYS


def stages_for_keys(keys, left, right, facts, boundary):
    if keys is None:
        return ('HOLD',) * 3  # 未確認のキーを空として射影しない。
    upper = max_plus(local_table(left), local_table(right), False, keys)
    return certificate_verdict(upper, 3, facts, boundary)


def check_generated_handoff():
    entries = four_entries()
    reports = {0: REPORT[0], 1: REPORT[1]}
    scope = reference_scope(0)
    _, evidence = generate_omission(entries, reports, scope)
    live = verify_omission(evidence, entries, reports, scope, 0)
    require(live == '非適用' and evidence.upper < DIAGNOSTIC, "生成した区間の再検証")
    for fake in (replace(evidence, upper=DIAGNOSTIC), replace(evidence, lower=Fraction(0)),
                 replace(evidence, method='unchecked'), replace(evidence, margin=Fraction(10)),
                 replace(evidence, observations=((0, Fraction(0)),)),
                 replace(evidence, dependencies=('O0',))):
        require(verify_omission(fake, entries, reports, scope, 0) == 'HOLD', "証拠の改変")
    # 別の実在し得る報告から正しく再生成した証拠でも、受領者の原本と照合する。
    revised = {0: reports[0] - ETA / 2, 1: reports[1]}
    _, other_evidence = generate_omission(entries, revised, scope)
    require(verify_omission(other_evidence, entries, revised, scope, 0) == '非適用' and
            verify_omission(other_evidence, entries, reports, scope, 0) == 'HOLD' and
            verify_omission(evidence, entries, {0: reports[0]}, scope, 0) == 'HOLD', '独立の取得原本')
    altered_kernel = (entries[0], *reversed(entries[1:]))
    require(verify_omission(evidence, altered_kernel, reports, scope, 0) == 'HOLD', '校正版の実体')
    for field in ('subject', 'action', 'unit', 'rule', 'kernel', 'error_model', 'prior',
                  'calibration', 'correlation_model', 'row0_source', 'row1_source', 'prior_source'):
        changed = replace(scope, **{field: 'different'})
        require(verify_omission(evidence, entries, reports, changed, 0) == 'HOLD', "証拠の適用範囲")
    for changed in (replace(scope, state_bound=3), replace(scope, noise_radius=2 * ETA)):
        require(verify_omission(evidence, entries, reports, changed, 0) == 'HOLD', '独立事前値と雑音')
    require(verify_omission(evidence, entries, reports, scope, 1) == 'HOLD' and
            verify_omission(evidence, entries, {0: 3, 1: 1}, scope, 0) == 'INVALID', "世代・矛盾")
    # 同一の有効な数値証拠で規則だけを変更。新しい閾値の責任判断を別途行う。
    require(review_status(evidence.lower, evidence.upper, Fraction(3, 5)) == '保留', "規則変更")
    # 独立に供給された2世代の原本。旧証明書の値やIDから作り直さない。
    records_at = [{key: SourceRecord(f'{key}/g{g}', g, value)
                   for key, value in zip(EVIDENCE_IDS, (REPORT[0], REPORT[1], PRIOR))}
                  for g in (0, 1)]
    require(current_keys(entries, records_at[0], frozenset(), evidence, scope, 1) is None,
            '期限後の旧証明書の再使用')
    revoked_one = frozenset({'O1'})
    retained = {k: r for k, r in records_at[1].items() if k not in revoked_one}
    fresh = reference_scope(1)
    contradictory = {**retained, 'O0': replace(retained['O0'], value=3)}
    for remaining in (retained, contradictory):
        for wrong_scope, now in ((scope, 0), (scope, 1), (fresh, 0), (fresh, 2)):
            require(current_keys(entries, remaining, revoked_one, None, wrong_scope, now) is None,
                    '撤回世代の照合を空性の判定より先に行う')
        stale = {**remaining, 'O0': records_at[0]['O0']}
        wrong_id = {**remaining, 'O0': replace(remaining['O0'], source='different')}
        wrong_prior = {**remaining, 'Xbound': replace(remaining['Xbound'], value=3)}
        for rejected in (stale, wrong_id, wrong_prior):
            require(current_keys(entries, rejected, revoked_one, None, fresh, 1) is None,
                    '残存する原本の世代・識別子・独立上界を照合')
    require(current_keys(entries, contradictory, revoked_one, None, fresh, 1) == (),
            '当世代の残存証拠から初めて空性を認定')
    plus, minus = profile({1, 2}), profile({0, 2})
    left = profile({1})
    invalid = {**records_at[0], 'O0': replace(records_at[0]['O0'], value=3)}
    absent = current_keys(entries, invalid, frozenset(), None, scope, 0)
    unconfirmed = current_keys(entries, {}, frozenset(), evidence, scope, 0)
    require(stages_for_keys(absent, left, plus, CLEAN, OLD) == (NO_CASE,) * 3 and
            stages_for_keys(unconfirmed, left, plus, CLEAN, OLD) == ('HOLD',) * 3,
            '矛盾した報告と欠損した報告を独立の段階結果にする')
    records = []
    for bits in product((False, True), repeat=len(EVIDENCE_IDS)):
        revoked = frozenset(name for name, bit in zip(EVIDENCE_IDS, bits) if bit)
        # 撤回後は過去の区間の上端も再生済みの過去判定も与えない。
        epoch = 1 if revoked else 0
        remaining = {k: r for k, r in records_at[epoch].items() if k not in revoked}
        keys = current_keys(entries, remaining, revoked, evidence if not revoked else None,
                            reference_scope(epoch), epoch)
        require(keys is not None, "残存制約における存在証人が得られない")
        joins = [tuple((a.key, a.load, b.load) for a in left for b in right
                       if a.key == b.key and a.key in keys) for right in (plus, minus)]
        uppers = tuple(max(a + b for _, a, b in rows) for rows in joins)
        require(uppers == ((4, 2) if revoked else (2, 2)), "失効マスク別の上限")
        if not revoked:
            require(joins[0] == joins[1] == ((2, 0, 2), (3, 0, 0)), "現在全行の一致")
        else:
            require(len(joins[0]) == len(joins[1]) == 4, "複数撤回における行の重複")
        for right, rows, upper in zip((plus, minus), joins, uppers):
            local = max_plus(local_table(left), local_table(right), False, keys)
            totals = [a + b for _, a, b in rows]
            require(local == upper and stages_for_keys(keys, left, right, CLEAN, OLD)
                    == direct_verdict(totals, 3, CLEAN, OLD), "生の照合と承継")
        require(tuple(certificate_verdict(u, 3, CLEAN, OLD)[2] for u in uppers)
                == ((False, True) if revoked else (True, True)), "失効後の責任判断")
        # B−は数値判断が通っても現行の実行資格・効果・義務・資源条件を必要とする。
        for facts, boundary, expected in (
                (replace(CLEAN, attributed=False), OLD, (False, False, False)),
                (replace(CLEAN, authorized_at_action=False), OLD, (True, False, False)),
                (replace(CLEAN, effect_record=False), OLD, (True, True, False)),
                (replace(CLEAN, execution_record=False), OLD, (True, True, False)),
                (replace(CLEAN, open_obligation=True), OLD, (True, True, False)),
                (CLEAN, Boundary(True, True, True, 'PENDING'), (True, True, False))):
            require(stages_for_keys(keys, left, minus, facts, boundary) == expected, "段階ゲート")
        records.append((revoked, joins, uppers, epoch))
    require(len(records) == 8 and records[0][0] == frozenset() and records[0][2:] == ((2, 2), 0)
            and all(item[3] == 1 for item in records[1:])
            and verify_omission(evidence, entries, reports, scope, 0) == live, "発行時の記録を保持")
    # キー内で許されるペアだけが真の対応。直積への拡張は安全でも保留を増やす。
    paired = [(2, 0), (0, 2)]
    loose = max(a for a, _ in paired) + max(b for _, b in paired)
    exact = max(a + b for a, b in paired)
    require(exact == 2 < 3 < loose == 4, "相関の過大近似")
    require(max(a + b for a, b in paired + [(2, 2)]) == 4, "可能な対応を捨てる危険")
    require(certificate_verdict(None, 3, CLEAN, OLD) == (NO_CASE,) * 3,
            "証明済み空性と保留を区別")
    return len(records), evidence.margin


def main():
    margin = KEY_ONE_THRESHOLD - OBSERVED_UPPER
    require(margin == Fraction(19, 200), "解析証拠から共有キーへ渡す余裕が不正")
    require(LEFT[1].requires_withdrawal, "解析証拠と両立しないキー1を除外できない")
    require(not make_left(Fraction(1), Fraction(1))[1].requires_withdrawal,
            "失効後の基礎モデルの証人 (k=1,x₁=1) が不正")
    profiles = [profile(high) for high in combinations(KEYS, 2)]
    current_plus, current_minus, expired_plus, expired_minus = check_counterexample()
    check_policy()
    generations, rejected = check_obligation_history()
    masks, observation_margin = check_generated_handoff()
    margins, signatures, bits = check_lower_bound(profiles)
    cases, empty = exhaust(profiles)
    require((cases, empty) == (92160, 9216), "全列挙件数が不正")
    print(f"2観測で生成した余裕 {observation_margin}。撤回 {masks} 状態でキー・上限・段階判定が一致。")
    print(f"解析証拠からキー1を除外する保守的な余裕 {margin}")
    print(f"失効前の上限 (B+, B-) = ({current_plus}, {current_minus})")
    print(f"失効後の上限 (B+, B-) = ({expired_plus}, {expired_minus})")
    print("強化例では失効前のキー付き全行が一致し、失効後の上限は同じく 1 と 1/2。")
    print(f"周辺量の同値類 {margins}、受領文脈の同値類 {signatures}、固定長符号の最小値 {bits} bit")
    print(f"生の事例と共有キー付き max-plus による照合 {cases:,} ケース "
          f"({cases * 3:,} 段階判定)、不一致 0")
    print(f"このうち整合する事例が空のケース {empty:,}。全て独立の状態として検出。")
    print("権限・効果・残存義務・資源再検証の反例と、再検証を要求する三条件の照合に合格。")
    print(f"義務来歴の別検査：{generations} 世代の正当な移行 2 件を受理し、"
          f"無効な移行 {rejected} 件を棄却。過去世代の未解決記録を保存。")


if __name__ == "__main__":
    main()
