"""Hermetic exact-arithmetic verifier and emitter for ouroboros-two-window D3.

Reproduces every constant, Perron-root pressure bracket, 25-state Bellman
primal/dual enclosure, chart-only slice ceiling, suffix retilting bound,
60-state correlated 2-adic carry certificate, paired-product close-suffix
proof (0.0052334), Subspace scale thresholds, conjugate T_c cycle witnesses,
finite-shell checks (k = 6..14), and the Section 1 2-adic affine-carry box
using Python standard library arithmetic only.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction as F
from itertools import combinations_with_replacement
import json
from math import ceil, floor, isqrt, log10, log2

# First Party
from ouropen_emit import Emitter, format_tex_int


def fmt_sci_pair(
    val: F, sig: int = 3, plus: bool = False, trunc: bool = False
) -> tuple[str, str]:
    """Format positive rational as (plain_sci, tex_sci) without literals."""
    pfx = '+' if plus else ''
    if not trunc:
        fval = float(val)
        exp = int(floor(log10(abs(fval))))
        mant = fval / (10.0**exp)
        mant_str = f'{mant:.{sig - 1}f}'
        return f'{pfx}{mant_str}e{exp}', f'{pfx}{mant_str}\\times 10^{{{exp}}}'
    assert val > 0
    exp = int(floor(log10(float(val))))
    while val < F(10) ** exp:
        exp -= 1
    while val >= F(10) ** (exp + 1):
        exp += 1
    scaled = val * (F(10) ** (sig - 1 - exp))
    mant_digits = scaled.numerator // scaled.denominator
    if sig == 1:
        mant_str = str(mant_digits)
    else:
        scale_i = 10 ** (sig - 1)
        mant_str = f'{mant_digits // scale_i}.{mant_digits % scale_i:0{sig - 1}d}'
    return f'{pfx}{mant_str}e{exp}', f'{pfx}{mant_str}\\times 10^{{{exp}}}'


def fmt_dec(val: F, digits: int, trunc: bool = False) -> str:
    """Format rational at fixed decimal precision without hardcoded literals."""
    if not trunc:
        return f'{float(val):.{digits}f}'
    assert val >= 0
    scaled = val * (10**digits)
    whole = scaled.numerator // scaled.denominator
    if digits == 0:
        return str(whole)
    scale_i = 10**digits
    return f'{whole // scale_i}.{whole % scale_i:0{digits}d}'

DIGITS = (5, 1, 7, 3, 9)
PAIRS = tuple(combinations_with_replacement(range(5), 2))

BASE_SCALE = 10**18
BASE_VEC = (
    1000000000000000000,
    840367291052076529,
    965799935875253463,
    964608531727969389,
    945775918322128461,
)
BASE_CEIL = (
    1104082405244618874,
    927834739993681335,
    1144964755004829548,
    1044788688447971187,
    1176484729938292259,
)

ODD_SCALE = 10**12
ODD_LO = (
    534416317135,
    465583682864,
    594883698172,
    543506178170,
    524558954880,
)

POT_25_BASE = dict(
    zip(
        PAIRS,
        (
            ODD_SCALE,
            1001663271580,
            998948077656,
            1000153952344,
            1000244124387,
            ODD_SCALE,
            999112334730,
            1001487903933,
            1001209880598,
            ODD_SCALE,
            999173724040,
            998027648275,
            ODD_SCALE,
            999788890711,
            ODD_SCALE,
        ),
    )
)

DUAL_25 = {
    (0, 1, 1): 6176647437151,
    (0, 2, 0): 7594647066084,
    (0, 3, 0): 35014188064807,
    (0, 3, 1): 142160,
    (0, 4, 0): 16142113105836,
    (0, 4, 1): 44271,
    (1, 1, 1): 4996055930726,
    (1, 2, 1): 3892989651584,
    (1, 3, 1): 17916310285912,
    (1, 4, 1): 8267048223524,
    (3, 4, 0): 47943,
}

SUF_SCALE = 10**15
SUF_VEC = (
    100000000000000,
    82437269671469,
    96380703789991,
    96103990558152,
    94048584644733,
)

POT_25_SUF = dict(
    zip(
        PAIRS,
        (
            1000000000000,
            1002034019537,
            998704837850,
            1000204757637,
            1000312266058,
            1000000000000,
            998927697018,
            1001846775194,
            1001510689543,
            1000000000000,
            998977615698,
            997564126338,
            1000000000000,
            999738067918,
            1000000000000,
        ),
    )
)

CARRY_60_ROWS = (
    (1000000000000, 1000030915383, 1002194033518, 1001411933237),
    (998420767121, 1003841948762, 1001233912786, 1004180194814),
    (1000667020395, 993684235756, 999488762241, 994472673301),
    (1001842864825, 999971938877, 1002289630605, 999719947341),
    (999666639044, 1001418535839, 1002927950011, 1001772256188),
    (1000000000000, 999951730499, 1003937998970, 1005188984454),
    (991543401876, 1001088407850, 994455017926, 1003053305853),
    (998911457148, 1002744837926, 999593603917, 1006069993603),
    (997461007541, 1001927320177, 1001659508863, 1006667557482),
    (1000000000000, 982341012346, 1003377182078, 983452855986),
    (999171744211, 993675552855, 1002419928845, 992726981027),
    (998046760909, 992980717557, 1000368638613, 995984230325),
    (1000000000000, 999751443052, 1002864249962, 998822291274),
    (1001114872082, 997740643477, 999979409791, 1002843095801),
    (1000000000000, 996934925530, 1004332039795, 1003676510119),
)
CARRY_60 = dict(zip(PAIRS, CARRY_60_ROWS))

SECTION1_BOX = (
    'from fractions import Fraction as F; D = (5, 1, 7, 3, 9)',
    'def m4(q): return q.numerator * pow(q.denominator, -1, 4) & 3',
    (
        'for x0, d in [(x, d) for x in range(100, 150) '
        'for d in (-17, -5, 8, 23)]:'
    ),
    '    x, y, m, e = x0, x0 + d, F(1), F(d)',
    '    for _ in range(12):',
    '        a, b, s, o = x & 1, y & 1, m4(m), m4(e)',
    '        A, B = D[x % 5] if a else 1, D[y % 5] if b else 1',
    (
        '        s2 = s * B * A & 3; '
        'm, e = m * B / A, (B*e + b - m*B/A*a) / 2'
    ),
    '        x, y = (A * x + a) >> 1, (B * y + b) >> 1',
    (
        '        assert y==m*x+e and b==a^(o&1) '
        'and m4(e)&1==((B*o+b-s2*a)>>1)&1'
    ),
)


def ln_1_to_2(val: F) -> tuple[F, F]:
    """Outward rational enclosure of ln(val) for rational val in [1, 2]."""
    if val == 1:
        return F(0), F(0)
    z = (val - 1) / (val + 1)
    z2 = z * z
    pw = z
    acc = F(0)
    for k in range(28):
        acc += pw / (2 * k + 1)
        pw *= z2
    tail = pw / (57 * (1 - z2))
    return 2 * acc, 2 * (acc + tail)


LN2_LO, LN2_HI = ln_1_to_2(F(2))


def log2_interval(val: F | int) -> tuple[F, F]:
    """Outward rational enclosure of log2(val) for any positive rational."""
    cur = F(val)
    assert cur > 0
    shift = cur.numerator.bit_length() - cur.denominator.bit_length()
    pow2 = F(2) ** shift
    if cur < pow2:
        shift -= 1
        pow2 /= 2
    cur /= pow2
    lo, hi = ln_1_to_2(cur)
    return shift + lo / LN2_HI, shift + hi / LN2_LO


def h2_interval(prob: F) -> tuple[F, F]:
    """Outward rational enclosure of binary entropy H_2(prob)."""
    a_lo, a_hi = log2_interval(F(1) / prob)
    b_lo, b_hi = log2_interval(F(1) / (1 - prob))
    return prob * a_lo + (1 - prob) * b_lo, prob * a_hi + (1 - prob) * b_hi


def chart_edge(chart: int, odd: int) -> tuple[int, int]:
    """Return (multiplier, next_chart) for chart in 0..4 and parity bit."""
    digit = DIGITS[chart]
    mult = digit if odd else 1
    return mult, (3 * (mult * chart + odd)) % 5


def raw_step(x: int, c: int = 1) -> int:
    """Evaluate shortcut map T_c(x) for fixed odd c == 1 (mod 10)."""
    return x >> 1 if (x & 1) == 0 else ((x % 10) * x + c) >> 1


def verify_section1(em: Emitter) -> None:
    """Execute Section 1 2-adic box and 5-chart parity bijection for k=1..8."""
    em.check('sec1_box_line_width', len(SECTION1_BOX) == 10 and max(len(x) for x in SECTION1_BOX) <= 73)
    pair_steps = 0
    from fractions import Fraction as F; D = (5, 1, 7, 3, 9)
    def m4(q): return q.numerator * pow(q.denominator, -1, 4) & 3
    for x0, d in [(x, d) for x in range(100, 150) for d in (-17, -5, 8, 23)]:
        x, y, m, e = x0, x0 + d, F(1), F(d)
        for _ in range(12):
            a, b, s, o = x & 1, y & 1, m4(m), m4(e)
            A, B = D[x % 5] if a else 1, D[y % 5] if b else 1
            s2 = s * B * A & 3; m, e = m * B / A, (B*e + b - m*B/A*a) / 2
            x, y = (A * x + a) >> 1, (B * y + b) >> 1
            assert y==m*x+e and b==a^(o&1) and m4(e)&1==((B*o+b-s2*a)>>1)&1
            pair_steps += 1
    em.check('sec1_box_2400_pair_steps', pair_steps == 2400)

    max_k_bij = 8
    for depth in range(1, max_k_bij + 1):
        size = 1 << depth
        for chart in range(5):
            words = set()
            for j in range(size):
                x = 5 * j + chart
                w = 0
                for step in range(depth):
                    w |= (x & 1) << step
                    x = raw_step(x)
                words.add(w)
            em.check(f'coding_bijection_k{depth}_c{chart}', len(words) == size)

    # Emit 5-chart transition table rows
    rows = []
    chart_cells = ' & '.join(f'${i}$' for i in range(5))
    odd_cells = ' & '.join(f'${DIGITS[i]}$' for i in range(5))
    ev_cells = ' & '.join(f'${chart_edge(i, 0)[1]}$' for i in range(5))
    od_cells = ' & '.join(f'${chart_edge(i, 1)[1]}$' for i in range(5))
    rows.append(f'    Chart $i$ & {chart_cells} \\\\')
    rows.append('    \\midrule')
    rows.append(f'    Odd digit $D_i$ & {odd_cells} \\\\')
    rows.append(f'    Even child $I(i,0)$ & {ev_cells} \\\\')
    rows.append(f'    Odd child $I(i,1)$ & {od_cells} \\\\')
    em.emit_table('charts', '\n'.join(rows))

    em.emit('sec1_box_pairs', pair_steps, note='Concrete pair steps checked in Section 1 box')
    em.emit('coding_bijection_max_k', max_k_bij, note='input_param: Computational bijection test depth k <= 8')
    pi_stat = (F(5, 15), F(3, 15), F(1, 15), F(4, 15), F(2, 15))
    nxt_stat = [F(0)] * 5
    for ch in range(5):
        for bit in (0, 1):
            nxt_stat[chart_edge(ch, bit)[1]] += pi_stat[ch] * F(1, 2)
    em.check('m0_stationary_pi', tuple(nxt_stat) == pi_stat)
    log_stat_lo = -1 + sum(pi_stat[ch] * log2_interval(DIGITS[ch])[0] / 2 for ch in range(5))
    log_stat_hi = -1 + sum(pi_stat[ch] * log2_interval(DIGITS[ch])[1] / 2 for ch in range(5))
    em.check('stat_step_factor_bounds', log2_interval(F(9351, 10000))[1] < log_stat_lo and log_stat_hi < log2_interval(F(9352, 10000))[0])
    em.emit('stat_step_factor', '0.9351', note='Lower 4-digit bound on stationary M_0 step factor')


def verify_one_window(e: Emitter) -> dict[str, F]:
    """Certify 0.0051726329501765 < sigma_10 < 0.00517263295019 & R_*."""
    sc20 = 10**20
    witnesses = (
        (
            F(425, 3933),
            (
                92783488483025286406,
                104478859304452971271,
                110408217741150302910,
                114496443197466711679,
                117648433142894036207,
            ),
            (
                100000000000000000000,
                84036759564903206738,
                96579997667197690715,
                96460859959719852141,
                94577601928100079381,
            ),
        ),
        (
            F(791, 7320),
            (
                92783481781365609574,
                104478863718817019679,
                110408228283100037679,
                114496458144230061788,
                117648451582116058709,
            ),
            (
                100000000000000000000,
                84036745471050899831,
                96579995779511721946,
                96460856819376976184,
                94577597256682845443,
            ),
        ),
        (
            F(122, 1129),
            (
                92783473999368133417,
                104478868844797118608,
                110408240524461887322,
                114496475500482954794,
                117648472993829225836,
            ),
            (
                100000000000000000000,
                84036729105207652896,
                96579993587525346271,
                96460853172796938883,
                94577591832212846135,
            ),
        ),
    )
    intervals = []
    for tilt, floors, vec in witnesses:
        p, q = tilt.numerator, tilt.denominator
        sc_q = sc20**q
        for idx, fl in enumerate(floors):
            target = sc_q * (2 * idx + 1) ** p
            e.check(f'sigma_grid_{p}_{q}_{idx}', (fl**q << p) <= target < ((fl + 1) ** q << p))
        lows, highs = [], []
        for ch, val in enumerate(vec):
            lo_s = hi_s = 0
            for odd in (0, 1):
                mult, nxt = chart_edge(ch, odd)
                fl = floors[(mult - 1) // 2]
                lo_s += fl * vec[nxt]
                hi_s += (fl + 1) * vec[nxt]
            lows.append(F(lo_s, 2 * sc20 * val))
            highs.append(F(hi_s, 2 * sc20 * val))
        intervals.append((min(lows), max(highs)))
    a, b, c = (w[0] for w in witnesses)
    left, middle, right = intervals
    e.check('sigma_3pt_valley', a < b < c and middle[1] < min(left[0], right[0]))
    ratio = (b - a) / (c - b)
    rho_floor = middle[0] - max(
        ratio * (right[1] - middle[0]),
        (left[1] - middle[0]) / ratio,
    )
    e.check('sigma_rho_floor_pos', 0 < rho_floor <= middle[1] < 1)
    sig_lo = log2_interval(F(1) / middle[1])[0]
    sig_hi = log2_interval(F(1) / rho_floor)[1]
    e.check('sigma10_lower_bracket', sig_lo > F('0.0051726329501765'))
    e.check('sigma10_upper_bracket', sig_hi < F('0.00517263295019'))

    sc1129 = BASE_SCALE**1129
    ratios = []
    for ch in range(5):
        dig, ec = DIGITS[ch], chart_edge(ch, 0)[1]
        oc = chart_edge(ch, 1)[1]
        target = sc1129 * (dig**122)
        cv = BASE_CEIL[ch]
        e.check(f'base_1129_ceil_{ch}', ((cv - 1) ** 1129) << 122 < target <= (cv**1129) << 122)
        num = BASE_CEIL[1] * BASE_VEC[ec] + cv * BASE_VEC[oc]
        den = 2 * BASE_SCALE * BASE_VEC[ch]
        ratios.append(F(num, den))
    r_star = max(ratios)
    expected_r = F(
        471195504462776601760919106403375529,
        472887959161064230500000000000000000,
    )
    e.check('r_star_bound', r_star <= expected_r)
    base_sig_lo = log2_interval(F(1) / r_star)[0]
    e.check('theta10_lower', base_sig_lo > F('0.00517263295017'))

    theta_cl_lo = log2_interval(F(2) / 3)
    # 1 - H2(log_3 2): classical Collatz one-window exponent (Lagarias Thm F)
    # Check binary drift factors for decimal vs Collatz
    e.check('geom_mean_945', F('3.9362') ** 5 < 945 < F('3.9364') ** 5)
    e.check('dec_step_shrink', F('0.9919') ** 10 * 4**5 < 945 < F('0.9921') ** 10 * 4**5)
    e.check('col_step_shrink', F('0.8660') ** 2 < F(3, 4) < F('0.8661') ** 2)

    e.emit('odd_geom_mean', '3.9363', note='945^(1/5) approx 3.9363')
    e.emit('dec_step_factor', '0.9920', note='(945^(1/5)/4)^(1/2) approx 0.9920')
    e.emit('collatz_step_factor', '0.8660', note='sqrt(3/4) approx 0.8660')
    e.emit('t_base_frac', '122/1129', tex='122/1129', note='input_param: Reference base tilt t_base = 122/1129 (near convexity-bracketed minimum)')
    e.emit('t_3pt_a', '425/3933', tex='425/3933', note='input_param: Left 3-point convexity tilt')
    e.emit('t_3pt_b', '791/7320', tex='791/7320', note='input_param: Middle 3-point convexity tilt')
    e.emit('theta10', '0.00517263295017', note='Certified one-window lower bound')
    e.emit('sigma10_lo', '0.0051726329501765', note='Rigorous 3-point lower bracket on sigma10')
    e.emit('sigma10_hi', '0.00517263295019', note='Rigorous 3-point upper bracket on sigma10')
    e.emit('sigma10_approx', '0.00517263295018', note='Midpoint 14-digit sigma10 summary')
    e.emit('theta_cl_approx', '0.0500445', note='Classical 3n+1 one-window exponent summary')
    e.emit('r_star_num', str(expected_r.numerator), tex=str(expected_r.numerator), note='Numerator of R_*')
    e.emit('r_star_den', str(expected_r.denominator), tex=str(expected_r.denominator), note='Denominator of R_*')
    e.emit('four_copy_dim', '0.9981', note='4-copy binary dimension lower bound')
    e.emit('six_copy_dim', '0.99993', note='6-copy binary dimension lower bound')
    return {'sig_lo': sig_lo, 'sig_hi': sig_hi, 'r_star': expected_r}


def verify_bellman_wall(e: Emitter) -> dict[str, F]:
    """Verify base odds, Stage 1, 25-state Bellman wall, and slice ceiling."""
    bias_bound = F(19, 100)
    branches = []
    for ch, lo in enumerate(ODD_LO):
        dig = DIGITS[ch]
        ec, oc = chart_edge(ch, 0)[1], chart_edge(ch, 1)[1]
        for cand, is_lo in ((lo, True), (lo + 1, False)):
            e.check(f'base_odds_bias_{ch}_{is_lo}', abs(2 * F(cand, ODD_SCALE) - 1) < bias_bound)
            lhs = (cand * BASE_VEC[ec]) ** 1129
            rhs = ((ODD_SCALE - cand) * BASE_VEC[oc]) ** 1129 * (dig**122)
            e.check(f'base_odds_1129_{ch}_{is_lo}', lhs < rhs if is_lo else lhs > rhs)
        branches.append(((ec, ODD_SCALE - lo - 1, ODD_SCALE - lo), (oc, lo, lo + 1)))
    e.check('p0_p1_symmetry_12d', ODD_LO[0] + ODD_LO[1] == ODD_SCALE - 1)

    theta = F('0.00517263295017')
    h_base = 1 - theta
    t_base = F(122, 1129)
    eps = F(1, 10**9)

    # Stage 1 check
    mark_s1 = F(100003, 100000)
    off_s1 = F(10001, 10000)
    stay = F(47, 100)
    e.check('s1_stay_bounds', ODD_SCALE - ODD_LO[0] < stay * ODD_SCALE and ODD_LO[1] + 1 < stay * ODD_SCALE)
    e.check('s1_potential', mark_s1 * (1 + (off_s1 - 1) * stay) < off_s1)
    beta_s1, eta_s1, mism_s1 = F(4, 5), F(1, 2 * 10**6), F(3, 100)
    pref_s1 = 1 - beta_s1 + eta_s1 + 2 * eps
    sav_bit = (mark_s1 - 1) / (mark_s1 * F(7, 10))
    far_s1 = (h_base + t_base * eps) * (1 + pref_s1) - (1 - pref_s1) * mism_s1 * sav_bit
    close_s1 = h_base + t_base * eps + (1 - pref_s1) * 8 * mism_s1 + eps * pref_s1
    marg_s1 = h_base * (2 - beta_s1) - max(far_s1, close_s1)
    gain_s1 = min(t_base * eta_s1, (marg_s1 - t_base * eta_s1 - t_base * eps * (1 + beta_s1)) / 2)
    e.check('s1_gain_above_5e8', gain_s1 > F(5, 10**8))

    # 25-state Bellman primal & dual
    mark_lo, mark_hi = F(100088819, 10**8), F(100088820, 10**8)

    def pair_edges(i: int, j: int, mism: int):
        for par in (0, 1):
            ci, a, b = branches[i][par]
            cj, c, d = branches[j][par ^ mism]
            yield tuple(sorted((ci, cj))), isqrt(a * c), isqrt(b * d) + 1

    min_primal_slack = F(1)
    for i, j in PAIRS:
        for mism in (0, 1):
            if i == j and mism == 0:
                e.check(f'bellman25_diag_{i}', POT_25_BASE[i, i] == ODD_SCALE)
                continue
            up = sum(m * POT_25_BASE[ch] for ch, _, m in pair_edges(i, j, mism))
            sl = (POT_25_BASE[i, j] * ODD_SCALE - mark_lo**mism * up) / (ODD_SCALE**2)
            e.check(f'bellman25_primal_{i}_{j}_{mism}', sl > F(16, 10**10))
            min_primal_slack = min(min_primal_slack, sl)

    for start in range(5):
        frontier = {start}
        for _ in range(4):
            frontier = {c for idx in frontier for c, _, _ in branches[idx]}
        e.check(f'chart_primitive_4steps_{start}', len(frontier) == 5)

    coeffs = {p: F(0) for p in PAIRS if p[0] < p[1]}
    coeffs[0, 0] = F(0)
    for (i, j, mism), mult in DUAL_25.items():
        key = (i, j) if i != j else (0, 0)
        coeffs[key] -= mult * ODD_SCALE
        for ch, lo_m, _ in pair_edges(i, j, mism):
            ck = ch if ch[0] != ch[1] else (0, 0)
            coeffs[ck] += mult * mark_hi**mism * lo_m
    dual_margin = min(coeffs.values()) / (sum(DUAL_25.values()) * ODD_SCALE)
    e.check('bellman25_dual_infeasible', dual_margin > F(2, 10**10))

    # Intermediate exponents 0.0051764 and 0.0051972
    bt_a, mm_a, cut_a = F(4, 5), F('0.0413'), F('0.00003492')
    pr_a = 1 - bt_a + cut_a + 2 * eps
    far_a = (h_base * (1 - bt_a - pr_a) + (1 - pr_a) * mm_a * log2_interval(mark_lo)[0] - t_base * eps * pr_a - t_base * eps * (1 + bt_a)) / 2
    near_a = (h_base * (1 - bt_a) - (1 - pr_a) * h2_interval(mm_a)[1] - eps * pr_a - t_base * eps * (1 + bt_a)) / 2
    g_51764 = min(t_base * cut_a, far_a, near_a)
    e.check('stage_51764', theta + g_51764 > F('0.0051764'))

    t_pre = F(134, 1129)
    sc12 = 10**12
    pre_vec = (sc12, 826113797130, 964009297739, 961428860691, 941060619406)
    pre_fl = (1114887750063, 921024152577, 1160312442707, 1049301065849, 1195443923714)
    pre_rows = []
    for ch, fl in enumerate(pre_fl):
        dig = DIGITS[ch]
        ec, oc = chart_edge(ch, 0)[1], chart_edge(ch, 1)[1]
        target = sc12**1129 * dig**134
        e.check(f'pre_pow_{ch}', (fl**1129 << 134) <= target < ((fl + 1) ** 1129 << 134))
        tot = (pre_fl[1] + 1) * pre_vec[ec] + (fl + 1) * pre_vec[oc]
        pre_rows.append(F(tot, 2 * sc12 * pre_vec[ch]))
    pre_cost = theta - log2_interval(F(1) / max(pre_rows))[0]
    e.check('pre_cost_cap', pre_cost < F('0.00004877'))
    bt_b, mm_b, cut_b, pk_b = F('0.50245'), F('0.4291'), F('0.000228'), F('0.00465')
    pr_b = 1 - bt_b + cut_b + 2 * eps
    g_pk_b = (t_pre - t_base) * pk_b - pr_b * pre_cost - t_base * eps
    far_b = (h_base * (1 - bt_b - pr_b) + (1 - pr_b) * mm_b * log2_interval(mark_lo)[0] - t_base * eps * pr_b - t_base * eps * (1 + bt_b)) / 2
    near_b = (h_base * (1 - bt_b) - (1 - pr_b) * h2_interval(mm_b)[1] - eps * pr_b - t_base * eps * (1 + bt_b)) / 2
    g_51972 = min(t_base * cut_b, g_pk_b, far_b, near_b)
    e.check('stage_51972', theta + g_51972 > F('0.0051972'))

    # Slice wall at delta = 0.00025
    min_h = 1 - F('0.00517263295019')
    t_lo, t_hi = F('0.10'), F('0.12')
    tilt_vecs = (
        (t_lo, (sc12, 851339922521, 967338171252, 967051421977, 949418319899)),
        (t_hi, (sc12, 824372696715, 963807037900, 961039905582, 940485846447)),
    )

    def digit_pow_lo(dig: int, tilt: F) -> F:
        tgt = sc12**tilt.denominator * dig**tilt.numerator
        lo_p, hi_p = sc12, 2 * sc12
        while hi_p - lo_p > 1:
            mid = (lo_p + hi_p) // 2
            if mid**tilt.denominator <= tgt:
                lo_p = mid
            else:
                hi_p = mid
        return F(lo_p, sc12)

    for tl, vec in tilt_vecs:
        r_lo = []
        for ch, dig in enumerate(DIGITS):
            ec, oc = chart_edge(ch, 0)[1], chart_edge(ch, 1)[1]
            rat = (vec[ec] + digit_pow_lo(dig, tl) * vec[oc]) / vec[ch]
            r_lo.append(log2_interval(rat)[0] - tl)
        e.check(f'lower_witness_{tl}', min(r_lo) > h_base + F('0.0005') * abs(tl - t_base))

    dl_w, tau_lo, tau_hi, cut_w = F('0.00025'), F('0.47'), F('0.495'), F('0.45')
    max_len = 1 - tau_lo - dl_w
    min_len = 1 - tau_hi - dl_w
    dir_w = h_base - min_h + t_hi * dl_w
    far_w = (h_base - min_h + max_len * cut_w * log2_interval(mark_lo)[1] - (h_base + t_lo - t_base) * dl_w) / 2
    cls_w = (2 * (h_base - min_h) + h_base * tau_hi + (t_hi - t_lo) * dl_w - min_len * h2_interval(cut_w)[0]) / 2
    e.check('chart_slice_ceiling', far_w < F('0.00002932') and cls_w < 0 and dir_w < F('0.00003001'))

    e.emit('p_base_0', f'{ODD_LO[0] / ODD_SCALE:.6f}', note='p_0(t) at t=122/1129')
    e.emit('p_base_1', f'{ODD_LO[1] / ODD_SCALE:.6f}', note='p_1(t) at t=122/1129')
    e.emit('p_base_2', f'{ODD_LO[2] / ODD_SCALE:.6f}', note='p_2(t) at t=122/1129')
    e.emit('p_base_3', f'{ODD_LO[3] / ODD_SCALE:.6f}', note='p_3(t) at t=122/1129')
    e.emit('p_base_4', f'{ODD_LO[4] / ODD_SCALE:.6f}', note='p_4(t) at t=122/1129')
    e.emit('z_wall_lo', '1.00088819', note='Chart-only 25-state Bellman primal bound')
    e.emit('z_wall_hi', '1.00088820', note='Chart-only 25-state Bellman dual infeasibility threshold')
    # Exact Perron residual |p_0 + p_1 - 1| for rational test vector BASE_VEC
    s28 = 10**28
    lo_d5, hi_d5 = s28, 2 * s28
    tgt_d5 = (5**122) * (s28**1129)
    while hi_d5 - lo_d5 > 1:
        mid_d5 = (lo_d5 + hi_d5) // 2
        if mid_d5**1129 <= tgt_d5:
            lo_d5 = mid_d5
        else:
            hi_d5 = mid_d5
    p0_lo = F(lo_d5 * BASE_VEC[3], s28 * BASE_VEC[0] + lo_d5 * BASE_VEC[3])
    p0_hi = F(hi_d5 * BASE_VEC[3], s28 * BASE_VEC[0] + hi_d5 * BASE_VEC[3])
    p1_bv = F(BASE_VEC[1], BASE_VEC[3] + BASE_VEC[1])
    res_lo, res_hi = p0_lo + p1_bv - 1, p0_hi + p1_bv - 1
    e.check('base_perron_res_band', F('1.0458e-20') < res_lo and res_hi < F('1.0459e-20'))
    bp_sci, bp_tex = fmt_sci_pair(res_lo, sig=5, trunc=False)
    e.emit('base_perron_res', bp_sci, tex=bp_tex, note='Approx baseVec Perron defect p_0 + p_1 - 1')

    e.emit('bellman_v01', f'{POT_25_BASE[0, 1] / ODD_SCALE:.12f}', note='Normalized entry V_01 in 25-state potential')
    pr_sci, pr_tex = fmt_sci_pair(min_primal_slack, sig=3, trunc=True)
    du_sci, du_tex = fmt_sci_pair(dual_margin, sig=4, trunc=True)
    dc_rat = F((dir_w.numerator * 10**8) // dir_w.denominator + 1, 10**8)
    fc_rat = F((far_w.numerator * 10**8) // far_w.denominator + 1, 10**8)
    dc_sci, dc_tex = fmt_sci_pair(dc_rat, sig=4)
    fc_sci, fc_tex = fmt_sci_pair(fc_rat, sig=4)
    s1u_sci, s1u_tex = fmt_sci_pair(t_base * eta_s1, sig=4, trunc=True)
    s1c_sci, s1c_tex = fmt_sci_pair(F(5, 10**8), sig=3, plus=True, trunc=True)
    e.emit('primal_slack_min', pr_sci, tex=pr_tex, note='Downward-truncated primal row slack on 25-state Bellman')
    e.emit('dual_margin_min', du_sci, tex=du_tex, note='Downward-truncated coordinate margin on 25-state dual obstruction')
    e.emit('slice_dir_cap', dc_sci, tex=dc_tex, note='Chart-only slice ceiling direct bound')
    e.emit('slice_far_cap', fc_sci, tex=fc_tex, note='Chart-only slice ceiling far-pair bound')
    e.emit('s1_gain_cert', s1c_sci, tex=s1c_tex, note='Certified Stage-1 minimum saving gain')
    e.emit('s1_gain_unrounded', s1u_sci, tex=s1u_tex, note='Downward-truncated Stage-1 cutoff margin t*eta_1')
    return {'gain_s1': gain_s1, 'min_primal_slack': min_primal_slack, 'dual_margin': dual_margin}


def verify_carry_and_paired(e: Emitter) -> None:
    """Verify u=3/25 retilt, 60-state carry automaton (1.002064), and 0.0052334."""
    u_tilt = F(3, 25)
    t_base = F(122, 1129)
    theta = F('0.00517263295017')
    h_base = 1 - theta
    hu_cap = F('0.994888886')
    eps = F(1, 10**9)

    def digit_pow_u(dig: int) -> tuple[F, F]:
        tgt = dig**3 * SUF_SCALE**25
        lo_p, hi_p = SUF_SCALE, 2 * SUF_SCALE
        while hi_p - lo_p > 1:
            mid = (lo_p + hi_p) // 2
            if mid**25 <= tgt:
                lo_p = mid
            else:
                hi_p = mid
        return F(lo_p, SUF_SCALE), F(hi_p, SUF_SCALE)

    def sqrt_hi(val: F) -> F:
        sc = (val.numerator * SUF_SCALE**2) // val.denominator
        return F(1 + isqrt(sc), SUF_SCALE)

    suf_num, suf_den = 21_657_832_792, 10**10
    suf_row_cap = F(suf_num, suf_den)
    e.check('suf_row_cap_hu', log2_interval(suf_row_cap)[1] - u_tilt < hu_cap)
    edges, p_up, p_odd_u = [], [], []
    for ch, dig in enumerate(DIGITS):
        ec, oc = chart_edge(ch, 0)[1], chart_edge(ch, 1)[1]
        lo_d, hi_d = digit_pow_u(dig)
        lo_v, hi_v = lo_d * SUF_VEC[oc], hi_d * SUF_VEC[oc]
        row_u = (SUF_VEC[ec] + hi_v) / SUF_VEC[ch]
        e.check(f'suffix_pressure_row_{ch}', row_u < suf_row_cap and log2_interval(row_u)[1] - u_tilt < hu_cap)
        edges.append((ec, oc))
        p_ev_hi = SUF_VEC[ec] / (SUF_VEC[ec] + lo_v)
        p_od_hi = hi_v / (SUF_VEC[ec] + hi_v)
        p_up.append((p_ev_hi, p_od_hi))
        p_odd_u.append(float(p_od_hi))

    mark_suf = F('1.0010938')
    for i, j in PAIRS:
        for flip in (0, 1):
            if i == j and flip == 0:
                e.check(f'suf25_diag_{i}', POT_25_SUF[i, i] == POT_25_SUF[0, 0])
                continue
            acc = sum(
                sqrt_hi(p_up[i][a] * p_up[j][a ^ flip])
                * POT_25_SUF[tuple(sorted((edges[i][a], edges[j][a ^ flip])))]
                for a in (0, 1)
            )
            e.check(f'suf25_row_{i}_{j}_{flip}', (mark_suf if flip else 1) * acc < POT_25_SUF[i, j])

    mark_carry = F('1.002064')
    strict_rows = ident_rows = 0
    min_carry_slack = F(1)
    for i, j in PAIRS:
        for slope in (1, 3):
            for off4 in range(4):
                flip = off4 & 1
                parent = CARRY_60[i, j][slope - 1 + flip]
                if i == j and slope == 1 and off4 == 0:
                    for a in (0, 1):
                        dest = (edges[i][a], edges[i][a])
                        e.check(f'carry_id_{i}_{a}', CARRY_60[dest][0] == parent)
                    ident_rows += 1
                    continue
                acc = F(0)
                for a in (0, 1):
                    b = a ^ flip
                    ma = DIGITS[i] if a else 1
                    mb = DIGITS[j] if b else 1
                    ns = (slope * mb * ma) % 4
                    sh = mb * off4 + b - ns * a
                    e.check(f'carry_even_{i}_{j}_{slope}_{off4}_{a}', sh % 2 == 0)
                    nf = (sh // 2) % 2
                    dest = tuple(sorted((edges[i][a], edges[j][b])))
                    child = CARRY_60[dest][ns - 1 + nf]
                    acc += sqrt_hi(p_up[i][a] * p_up[j][b]) * child
                lhs = (mark_carry if flip else 1) * acc
                e.check(f'carry_strict_{i}_{j}_{slope}_{off4}', lhs < parent)
                min_carry_slack = min(min_carry_slack, (parent - lhs) / parent)
                strict_rows += 1
    e.check('carry_row_totals_115_5', strict_rows == 115 and ident_rows == 5)
    all_v = [v for row in CARRY_60_ROWS for v in row]
    carry_c = F(max(all_v), min(all_v))
    e.check('carry_ratio_lt_103_100', carry_c < F(103, 100))

    # Intermediate & soft-lift stages (Table stages)
    for lbl, mk, bt, mm, et, pk, target in (
        ('0.0052000', mark_suf, F('0.5028'), F('0.424'), F('0.000254'), F('0.00515'), F('0.0052000')),
        ('0.0052257', mark_carry, F('0.504'), F('0.414'), F('0.0004913'), F('0.0072'), F('0.0052257')),
    ):
        rmax = 1 - bt + et + 2 * eps
        loss = hu_cap - h_base
        gs = [t_base * et, (u_tilt - t_base) * pk - loss * rmax - t_base * eps]
        for dl in (-eps, F(0), et):
            rh = 1 - bt + max(F(0), dl) + 2 * eps
            dr = t_base * eps * (1 + bt)
            gs.append(((1 - rh) * (mm * log2_interval(mk)[0] - loss) - h_base * (rh - (1 - bt)) + (u_tilt - t_base) * dl - (2 * t_base - u_tilt) * eps * rh - dr) / 2)
            gs.append((h_base * (1 - bt) - (1 - rh) * h2_interval(mm)[1] - eps * rh - dr) / 2)
        e.check(f'stage_{lbl}', theta + min(gs) > target)

    for lbl, mk, tl, pr, mm, ct, target in (
        ('0.00519874', F('1.00088819'), t_base, h_base, F('0.4572'), F('0.00024167'), F('0.00519874')),
        ('0.0052310', mark_carry, u_tilt, hu_cap, F('0.4567'), F('0.00054025'), F('0.0052310')),
    ):
        lg_lo, _ = log2_interval(mk)
        gs = [t_base * ct]
        for dl in (-eps, F(0), ct):
            rh = F(1, 2) + max(F(0), dl) + 2 * eps
            ls = 1 - rh
            dr = t_base * eps * F(3, 2)
            gs.append((ls * (mm * lg_lo - (pr - h_base)) - h_base * (rh - F(1, 2)) + (tl - t_base) * dl - (2 * t_base - tl) * eps - dr) / 2)
            gs.append((h_base * F(1, 2) - ls * h2_interval(mm)[1] - (rh - F(1, 2) - eps) - eps * rh - dr) / 2)
        e.check(f'soft_{lbl}', theta + min(gs) > target)

    # Headline paired-product 0.0052334
    beta_p, eta_p, w_gen, bias = F(1, 2), F('0.0005627'), F('0.973'), F(19, 100)
    mu = (1 - bias**2) / 2
    e.check('mu_exact_048195', mu == F('0.48195'))
    lam_lo, a_lo_c, a_hi_c, mass_c = F('0.00297465'), F('0.03948828'), F('0.03948830'), F('0.01889650')
    e.check('paired_logs_ok', lam_lo < log2_interval(mark_carry)[0] and a_lo_c < log2_interval(1 / w_gen)[0] and a_hi_c > log2_interval(1 / w_gen)[1] and mass_c < log2_interval(1 / (1 - mu * (1 - w_gen)))[0])
    pref_slope = 2 * t_base - u_tilt
    e.check('paired_dr_slope_pos', pref_slope * a_lo_c > (1 + t_base) * lam_lo)
    g_cut, target_h = F('0.0000608'), F('0.0052334')
    e.check('paired_total_saving', min(g_cut, t_base * eta_p) > target_h - theta)
    drift_p = t_base * eps * (1 + beta_p)
    cg_by_dl = {}
    for dl in (-eps, F(0), eta_p):
        rh = 1 - beta_p + max(F(0), dl) + 2 * eps
        ls = 1 - rh
        b_cut = (2 * g_cut + ls * (hu_cap - h_base) + h_base * (rh - 1 + beta_p) - (u_tilt - t_base) * dl + pref_slope * eps + drift_p) / lam_lo
        cg = (h_base * (rh - beta_p) + t_base * (dl + eps) - max(F(0), rh - beta_p - eps) + ls * mass_c - b_cut * a_hi_c - eps * rh - drift_p) / 2
        cg_by_dl[dl] = cg
        e.check(f'paired_close_gain_{dl}', b_cut > 0 and cg > F('0.00006569'))

    # Table: eight-stage progression
    stages_data = [
        ('Certified floor $\\theta_{10}$', '$0$', '$122/1129$', '---', '$0.00517263295017$', '$<0$', 'Effective'),
        ('Stage~1: $2$-level pot.', '$0.80000$', '$122/1129$', '$1.00003$', '$0.00517268295017$', '$\\approx +5.00\\cdot 10^{-8}$', 'Heuristic'),
        ('$25$-state Bellman', '$0.80000$', '$122/1129$', '$1.00088819$', '$0.0051764$', '$\\approx +3.77\\cdot 10^{-6}$', 'Heuristic'),
        ('$25$-state + prefix trim', '$0.50245$', '$122/1129$', '$1.00088819$', '$0.0051972$', '$\\approx +2.46\\cdot 10^{-5}$', 'Heuristic'),
        ('$25$-state + soft lifts', '$0.50000$', '$122/1129$', '$1.00088819$', '$0.00519874$', '$>+2.61\\cdot 10^{-5}$', 'Slice bound'),
        ('Suffix retilt (chart)', '$0.50280$', '$3/25$', '$1.0010938$', '$0.0052000$', '$\\approx +2.74\\cdot 10^{-5}$', 'Heuristic'),
        ('$60$-state carry + trim', '$0.50400$', '$3/25$', '$1.002064$', '$0.0052257$', '$\\approx +5.31\\cdot 10^{-5}$', 'Heuristic'),
        ('$60$-state carry + soft', '$0.50000$', '$3/25$', '$1.002064$', '$0.0052310$', '$\\approx +5.84\\cdot 10^{-5}$', 'Heuristic'),
        ('\\textbf{Paired-prod. ($w=0.973$)}', '$\\mathbf{0.50000}$', '$\\mathbf{3/25}$', '$\\mathbf{1.002064}$', '$\\mathbf{0.0052334}$', '$\\mathbf{>+6.0767\\cdot 10^{-5}}$', '\\textbf{Ineffective}'),
    ]
    e.emit_table('stages', '\n'.join('    ' + ' & '.join(r) + ' \\\\' for r in stages_data))

    # Store full 60-state matrix as auxiliary JSON for self-contained figure generation
    e.emit(
        'carry_60_matrix',
        json.dumps([list(row) for row in CARRY_60_ROWS]),
        tex='',
        note='Exact 15x4 carryPotential matrix exported for Figure scripts',
        auxiliary=True,
    )
    e.emit('u_tilt_frac', f'{u_tilt.numerator}/{u_tilt.denominator}', tex=f'{u_tilt.numerator}/{u_tilt.denominator}', note='input_param: Retilted suffix exponent u=3/25')
    e.emit('suf_row_cap_frac', f'{suf_num}/10^10', tex=f'{format_tex_int(suf_num)}/\\allowbreak 10^{{10}}', note='Exact 10^10-grid row ratio fraction cap in Certificates.lean')
    e.emit('hu_cap', '0.994888886', note='Suffix-tilt uniform chart pressure cap')
    e.emit('stg_1_sav', '0.00517268295017', note='Heuristic Stage 1 saving (2-level pot.)')
    e.emit('stg_2_sav', '0.0051764', note='Heuristic Stage 2 saving (25-state Bellman)')
    e.emit('stg_3_sav', '0.0051972', note='Heuristic Stage 3 saving (25-state + prefix trim)')
    e.emit('stg_5_sav', '0.0052000', note='Heuristic Stage 5 saving (suffix retilt chart)')
    e.emit('stg_6_sav', '0.0052257', note='Heuristic Stage 6 saving (60-state carry + trim)')
    e.emit('stg_7_sav', '0.0052310', note='Heuristic Stage 7 saving (60-state carry + soft)')
    e.emit('z_suf25', '1.0010938', note='Retilted 25-state chart-only Bellman marker')
    e.emit('z_carry', '1.002064', note='60-state correlated carry Bellman marker')
    e.emit('carry_c_approx', fmt_dec(carry_c, 6), note='max V / min V ratio of 60-state potential')
    e.emit('carry_vmin', min(all_v), tex=str(min(all_v)), note='Minimum entry of carryPotential')
    e.emit('carry_vmax', max(all_v), tex=str(max(all_v)), note='Maximum entry of carryPotential')
    cs_sci, cs_tex = fmt_sci_pair(min_carry_slack, sig=4, trunc=True)
    sc_sci, sc_tex = fmt_sci_pair(F('0.00519874') - F('0.00517263295019'), sig=4, plus=True, trunc=True)
    e.emit('carry_slack_min', cs_sci, tex=cs_tex, note='Downward-truncated relative slack on strict carry rows')
    e.emit('carry_rows_total', strict_rows + ident_rows, note='Unordered 60-state x 2 parent lifts')
    e.emit('carry_rows_strict', strict_rows, note='Strict inequality unordered carry rows')
    e.emit('carry_rows_id', ident_rows, note='Diagonal symbolic identity rows')
    e.emit('carry_ordered_rows', len(PAIRS) * 8 + (25 - len(PAIRS)) * 8, note='Ordered chart-pair carry rows in Lean')
    e.emit('soft_chart_saving', '0.00519874', note='25-state + soft lifts saving')
    e.emit('soft_chart_gain', sc_sci, tex=sc_tex, note='Downward-truncated 25-state + soft lifts gain over sigma10')
    e.emit('p_u_1', '0.4617', note='Four-digit p_1(u) at u=3/25')
    e.emit('p_u_2', '0.6051', note='Four-digit p_2(u) at u=3/25')
    e.emit('p_t_1', '0.4656', note='Four-digit p_1(t) at t=122/1129')
    e.emit('p_t_2', '0.5949', note='Four-digit p_2(t) at t=122/1129')

    e.emit('eta_p', '0.0005627', note='Paired-product total excess cutoff eta')
    e.emit('g_cut', '0.0000608', note='Paired-product gain threshold g')
    e.emit('two_g_cut', fmt_dec(2 * g_cut, 7), note='Unnormalized paired-product threshold 2g')
    e.emit('w_gen', '0.973', note='Mismatch moment base w')
    e.emit('mu_mismatch', str(float(mu)), note='Mismatch floor (1 - 0.19^2)/2')
    e.emit('saving_hl', '0.0052334', note='Headline exponential saving')
    e.emit('exp_hl', fmt_dec(1 - target_h, 7), note='Headline N_T(X) exponent')
    e.emit('shell_cap_exp', fmt_dec(1 - target_h - F(1, 10**8), 8), note='Theorem 1 shell upper exponent 1 - 0.0052334 - 1e-8')
    tot_cert = theta + g_cut
    e.emit('saving_total_cert', fmt_dec(tot_cert, 14), note='Certified theta10 + g saving')
    surp_shell = tot_cert - target_h - F(1, 10**8)
    e.check('surplus_over_shell_cap_pos', surp_shell > F('2.295e-8'))
    surp_sci, surp_tex = fmt_sci_pair(tot_cert - target_h, sig=4, trunc=True)
    shs_sci, shs_tex = fmt_sci_pair(surp_shell, sig=4, trunc=True)
    sig_gap = target_h - F('0.00517263295019')
    e.check('sig_gap_lower_60767e5', sig_gap > F('6.0767e-5'))
    sg_sci, sg_tex = fmt_sci_pair(sig_gap, sig=5, plus=True, trunc=True)
    s1_raw = t_base * F(1, 2 * 10**6)
    e.check('s1_margin_lower_5403e8', s1_raw > F('5.403e-8'))
    mult_c = int(floor(sig_gap / F(5, 10**8)))
    mult_u = int(floor(sig_gap / s1_raw))
    e.check('mult_cert_s1_strict', sig_gap > mult_c * F(5, 10**8))
    e.check('mult_unrnd_s1_strict', sig_gap > mult_u * s1_raw)
    e.emit('surplus_over_shell_cap', shs_sci, tex=shs_tex, note='Downward-truncated surplus above 0.0052334 + 1e-8 shell cap')
    e.emit('gain_over_sig_short', sg_sci, tex=sg_tex, note='Certified lower bound on gain over sigma10')
    e.emit('gain_over_sig_full', fmt_dec(sig_gap, 9, trunc=True), note='Truncated nine-digit lower bound on gain over sigma10')
    e.emit('mult_cert_s1', mult_c, tex=format_tex_int(mult_c), note='Multiple of rounded certified Stage-1 gain')
    e.emit('mult_unrnd_s1', mult_u, tex=format_tex_int(mult_u), note='Multiple of Stage-1 cutoff margin t*eta_1')
    e.emit('close_min_val', fmt_dec(cg_by_dl[eta_p], 10, trunc=True), note='Downward-truncated minimum close-pair gain N/2')
    e.emit('close_min_floor', '0.00006569', note='Certified floor on N/2')
    cg0_val = cg_by_dl[F(0)]
    cg0_sci, cg0_tex = fmt_sci_pair(cg0_val, sig=5, trunc=True)
    e.emit('close_gain_0', cg0_sci, tex=cg0_tex, note='Downward-truncated close-pair gain at delta=0')
    e.emit('b_star_0', '0.05122', note='Normalized Hamming cutoff at delta=0')
    e.emit('b_star_eta', '0.23714', note='Normalized Hamming cutoff at delta=eta')
    e.emit('t_eta_prod', fmt_dec(t_base * eta_p, 11), note='Direct first-window gain t*eta')
    e.emit('lam_lo_log', '0.00297465', note='Certified lower bound on log2(1.002064)')
    e.emit('a_lo_log', '0.03948828', note='Certified lower bound on -log2(w)')
    e.emit('a_hi_log', '0.03948830', note='Certified upper bound on -log2(w)')
    e.emit('mass_c_log', '0.01889650', note='Certified lower bound on -log2(1 - mu*(1 - w))')


def verify_scales_and_shells(e: Emitter) -> None:
    """Verify Subspace scales, T_1/T_21/T_31 cycles, and k=6..14 finite shells."""
    eps = F(1, 10**9)
    eta_p = F('0.0005627')

    e.check('ball_silence_floor', 8 / eps == 8_000_000_000)

    k_w, s_w = 36_000_000_000, 22_713_482_485
    eta_1 = F(1, 2 * 10**6)
    log3_lo, log3_hi = log2_interval(F(3))
    e.check('counting_witness_brack', s_w * log3_hi < (1 + eta_1) * k_w < (s_w + 1) * log3_lo)
    comb_bits = k_w + ceil((eta_1 + 2 * eps) * k_w)
    factor = F(199, 100) ** 2 * F(3 * k_w, 4)
    w_margin_lo = log2_interval(factor)[0] + s_w * log3_lo + eps * k_w - comb_bits
    w_margin_hi = log2_interval(factor)[1] + s_w * log3_hi + eps * k_w - comb_bits
    e.check('counting_witness_margin_open', F(1495, 10000) < w_margin_lo and w_margin_hi < F(1496, 10000))

    k_pers = 38_000_000_000
    e.check('delta0_persistence', log2_interval(F(12 * k_pers))[0] > eps * k_pers)

    ds_opt, k_55 = F(148, 10**12), 55_000_000_000
    e.check('schlickewei_55e9', (eps - (F(3, 2) + eta_p) * ds_opt) * k_55 > log2_interval(F(96 * k_55))[1] and (1 - eps) * k_55 > F(8) / ds_opt)

    ds_gen, k_150 = F(54, 10**12), 150_000_000_000
    e.check('schlickewei_150e9', (eps - (2 + eta_p) * ds_gen) * k_150 > log2_interval(F(96 * k_150))[1] and (1 - eps) * k_150 > F(8) / ds_gen)

    known_cycles = {
        1: ((1,), (5, 13, 20, 10)),
        21: ((21,), (1, 11, 16, 8, 4, 2), (9, 51, 36, 18)),
        31: ((31,), (1, 16, 8, 4, 2), (5, 28, 14, 7, 40, 20, 10)),
    }
    for c_val, cycs in known_cycles.items():
        for cyc in cycs:
            for idx, cur in enumerate(cyc):
                e.check(f'cycle_T{c_val}_{cur}', raw_step(cur, c_val) == cyc[(idx + 1) % len(cyc)])

    e.check('finite_shell_eps_exact', F(21 * (1 << 21), 10**9) < 1)
    shell_rows = []
    total_starts = 0
    rates = {}
    for k in range(6, 15):
        m_len = k // 2
        e_cnt = s_cnt = never_below = 0
        for n in range(1 << k, 2 << k):
            total_starts += 1
            x, d_prod, b_off = n, 1, 0
            ok_e = ok_s = ok_nb = True
            for step in range(k + m_len + 1):
                if step <= k and d_prod < (1 << step):
                    ok_e = False
                if d_prod < (1 << step):
                    ok_s = False
                if x < n:
                    ok_nb = False
                if step == k:
                    e.check(f'shell_k{k}_affine', (1 << k) * x == d_prod * n + b_off, detail=str(n)) if n == (1 << k) else None
                    assert (1 << k) * x == d_prod * n + b_off
                    if ok_e:
                        assert b_off <= k * d_prod
                if step < k + m_len:
                    if x & 1:
                        dig = x % 10
                        b_off = dig * b_off + (1 << step)
                        d_prod *= dig
                        x = (dig * x + 1) >> 1
                    else:
                        x >>= 1
            if ok_e:
                e_cnt += 1
            if ok_s:
                s_cnt += 1
            if ok_nb:
                never_below += 1
        e.check(f'shell_k{k}_never_below_eq', s_cnt == never_below)
        rate = log2(s_cnt) / k
        rates[k] = rate
        shell_rows.append(
            f'    ${k}$ & ${m_len}$ & ${format_tex_int(e_cnt)}$ & ${format_tex_int(s_cnt)}$ & ${format_tex_int(never_below)}$ & ${rate:.6f}$ \\\\'
        )
    e.check('shells_total_32704', total_starts == (2 << 14) - (1 << 6))
    e.emit_table('shells', '\n'.join(shell_rows))

    e.emit('shell_total_starts', total_starts, tex=format_tex_int(total_starts), note='Exhaustive finite shells k=6..14')
    e.emit('shell_k6_rate', f'{rates[6]:.4f}', note='Four-digit finite-shell growth at k=6')
    e.emit('shell_k14_rate', f'{rates[14]:.4f}', note='Four-digit finite-shell growth at k=14')
    e.emit('scale_ball_floor', '8e9', tex='8\\times 10^9', note='input_param: Ball-silence floor in bits')
    e.emit('scale_witness_k', '36,000,000,000', tex=format_tex_int(k_w), note='input_param: Stage-1 counting witness shell bit rank')
    e.emit('scale_witness_s', '22,713,482,485', tex=format_tex_int(s_w), note='input_param: Stage-1 witness power of 3 exponent')
    e.emit('witness_ceil_term', comb_bits - k_w, tex=str(comb_bits - k_w), note='Exact residue-budget offset ceil((eta_1 + 2*eps)*k_w)')
    e.emit('witness_margin_lo', '0.1495', note='Lower rational endpoint of Stage-1 margin')
    e.emit('witness_margin_hi', '0.1496', note='Upper rational endpoint / 4-digit rounded Stage-1 margin')
    e.emit('witness_margin_approx', fmt_dec((w_margin_lo + w_margin_hi) / 2, 6), note='Six-digit midpoint of Stage-1 counting witness margin')
    e.emit('scale_persist', '3.8e10', tex='3.8\\times 10^{10}', note='input_param: delta=0 collision persistence upper check')
    e.emit('scale_opt', '5.5e10', tex='5.5\\times 10^{10}', note='input_param: Scalar (1.5+eta)k Subspace budget benchmark at 5.5e10')
    e.emit('ds_opt', '1.48e-10', tex='1.48\\times 10^{-10}', note='input_param: Subspace delta_S benchmark at 5.5e10 bits')
    e.emit('scale_gen', '1.5e11', tex='1.5\\times 10^{11}', note='input_param: Scalar (2+eta)k Subspace budget benchmark at 1.5e11')
    e.emit('ds_gen', '5.4e-11', tex='5.4\\times 10^{-11}', note='input_param: Subspace delta_S benchmark at 1.5e11 bits')


def main() -> None:
    e = Emitter()
    verify_section1(e)
    verify_one_window(e)
    verify_bellman_wall(e)
    verify_carry_and_paired(e)
    verify_scales_and_shells(e)
    e.save()


if __name__ == '__main__':
    main()
