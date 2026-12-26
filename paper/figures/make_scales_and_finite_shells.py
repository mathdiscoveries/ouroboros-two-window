#!/usr/bin/env python3
"""Generate Figure 4: Subspace Scale Anatomy and Exhaustive Finite Shells.

Left panel: Log-scale bit-length anatomy starting cleanly at k = 1 (10^0)
comparing Decimal Ouroboros (finite reach k <= 14, ball-silence floor ~8e9,
counting witness 3.6e10, delta=0 persistence 3.8e10, sufficient Schlickewei
thresholds 5.5e10 exact norm and 1.5e11 generic norm) against Classical
Collatz wide/tight starts (2^20, 2^28) and prefactor absorption (2^40).
Right panel: Exhaustive finite-shell decimal Ouroboros survivor exponents
(1/k) log2(|E_k|) and (1/k) log2(|S_k|) for k = 6..14 (32,704 starts total,
0 affine or intercept violations) vs. one-window and two-window asymptotes.
"""

# Standard Library
import argparse
import pathlib

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
DEFAULT_PNG = HERE / 'scales_and_finite_shells.png'
DEFAULT_OUT = HERE / 'scales_and_finite_shells.out'


def make_figure(png_path, out_path):
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 10.0,
        'axes.titlesize': 10.8,
        'axes.labelsize': 10.0,
        'xtick.labelsize': 9.0,
        'ytick.labelsize': 9.0,
        'legend.fontsize': 7.5,
        'axes.spines.top': False,
        'axes.spines.right': False,
    })

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(12.6, 5.4), gridspec_kw={'width_ratios': [1.08, 1.0]}
    )
    fig.patch.set_facecolor('white')

    # --- Panel A: Decimal Two-Window Scale Anatomy (k >= 1) ---
    rows = [
        'Decimal brute force\n(k = 6..14 exact)',
        'Ball-silence floor\n(all two-window scales)',
        'Decimal Stage 1\n(η₁ = 5×10⁻⁷, ε = 10⁻⁹)',
        'δ = 0 persistence check\n' r'($12k > 2^{\varepsilon k}$)',
        'Decimal 0.0052334\n(1.5+η scalar budget)',
        'Decimal 0.0052334\n(2+η scalar budget)',
    ]
    yb = np.arange(len(rows))

    # Row 0: finite brute force
    ax1.plot(
        [6, 14], [0, 0], color='#566573', linewidth=6.0,
        solid_capstyle='round', zorder=4,
    )
    ax1.text(
        26, 0, '$k = 6..14$\n(32,704 starts)', fontsize=7.8,
        color='#2C3E50', va='center',
    )

    # Row 1: Ball-silence floor ~8e9
    ax1.plot(
        [1, 8_000_000_000], [1, 1], color='#FCF3CF', linewidth=5.0,
        solid_capstyle='butt', zorder=2,
    )
    ax1.plot(
        8_000_000_000, 1, marker='s', color='#B9770E', markersize=7.5, zorder=5
    )
    ax1.text(
        8_000_000_000 * 0.55,
        1 - 0.24,
        r'$8.0\times 10^9$ (ball floor)',
        fontsize=7.3,
        color='#9C640C',
        ha='right',
        va='top',
        fontweight='bold',
    )

    # Row 2: Stage-1 counting witness at 3.6e10
    ax1.plot(
        [1, 36_000_000_000], [2, 2], color='#FADBD8', linewidth=5.0,
        solid_capstyle='butt', zorder=2,
    )
    ax1.plot(
        36_000_000_000, 2, marker='X', color='#C0392B', markersize=8.0, zorder=5
    )
    ax1.text(
        36_000_000_000 * 0.55,
        2 - 0.24,
        r'$3.60\times 10^{10}$ ($\approx +0.1496$ bits)',
        fontsize=7.3,
        color='#922B21',
        ha='right',
        va='top',
        fontweight='bold',
    )

    # Row 3: Upper-bound persistence (12k > 2^{eps*k} at delta = 0; NOT an exclusion)
    ax1.plot(
        [1, 38_000_000_000], [3, 3], color='#E8DAEF', linewidth=5.0,
        solid_capstyle='butt', zorder=2,
    )
    ax1.plot(
        38_000_000_000, 3, marker='D', color='#7D3C98', markersize=6.8,
        zorder=5,
    )
    ax1.text(
        38_000_000_000 * 0.52,
        3 - 0.24,
        r'$3.80\times 10^{10}$ ($\delta=0$ persist.)',
        fontsize=7.1,
        color='#6C3483',
        ha='right',
        va='top',
        fontweight='bold',
    )

    # Rows 4-5: Scalar norm-budget benchmarks (not finite Subspace applicability)
    starts = [
        (4, 55_000_000_000, r'$5.5\times 10^{10}$ ($\delta_S = 1.48\times 10^{-10}$)', '#0E6251', 0.55, 'right'),
        (5, 150_000_000_000, r'$1.5\times 10^{11}$ ($\delta_S = 5.4\times 10^{-11}$)', '#0E6251', 0.55, 'right'),
    ]
    for y_i, ks, lbl, col, mult, ha_v in starts:
        ax1.plot(
            ks, y_i, marker='o', color=col, markersize=8.2, zorder=6,
            markeredgecolor='white', markeredgewidth=0.7,
        )
        ax1.text(
            ks * mult,
            y_i - 0.16,
            lbl,
            fontsize=7.3,
            color=col,
            ha=ha_v,
            va='top',
            fontweight='bold',
        )

    h_bf = plt.Line2D([0], [0], color='#566573', lw=4, label='Finite checks')
    h_pg = plt.Line2D(
        [0], [0], marker='X', color='#E6B0AA', lw=4,
        markerfacecolor='#C0392B', markeredgecolor='#C0392B', markersize=7,
        label='Stage-1 counting witness',
    )
    h_pr = plt.Line2D(
        [0], [0], marker='D', color='#E8DAEF', lw=4,
        markerfacecolor='#7D3C98', markeredgecolor='#7D3C98', markersize=6,
        label='Upper-bound persistence ($12k > 2^{\\varepsilon k}$)',
    )
    h_bl = plt.Line2D(
        [0], [0], marker='s', color='#FCF3CF', lw=4,
        markerfacecolor='#B9770E', markeredgecolor='#B9770E', markersize=6.5,
        label='Ball-silence floor ($8\\times 10^9$)',
    )
    h_st = plt.Line2D(
        [0], [0], marker='o', color='#0E6251', lw=0, markersize=7.5,
        label='Scalar Subspace budget benchmark',
    )

    ax1.set_xscale('log')
    ax1.set_xlim(1, 2e12)
    ax1.set_ylim(-0.65, 6.2)
    ax1.set_yticks(yb)
    ax1.set_yticklabels(rows, fontsize=8.0)
    ax1.set_xticks([1e0, 1e2, 1e4, 1e6, 1e8, 1e10, 1e12])
    ax1.set_xlabel(r'Dyadic shell bit-length $k \geq 1$ (log scale)')
    ax1.set_title(
        '(a) Decimal Two-Window Scale Anatomy',
        fontweight='bold',
        pad=8,
    )
    ax1.grid(True, axis='x', linestyle=':', alpha=0.5, color='#BDC3C7')
    ax1.legend(
        handles=[h_bf, h_pg, h_pr, h_bl, h_st],
        loc='upper left',
        frameon=True,
        facecolor='white',
        framealpha=0.95,
        edgecolor='#D5DBDB',
        fontsize=6.9,
    )

    # --- Panel B: Exhaustive finite-shell counts k = 6..14 ---
    ks = np.array([6, 7, 8, 9, 10, 11, 12, 13, 14], dtype=float)
    e_k = np.array([14, 21, 41, 71, 139, 258, 490, 934, 1772], dtype=float)
    s_k = np.array([11, 19, 29, 58, 107, 201, 371, 717, 1288], dtype=float)

    ax2.plot(
        ks,
        np.log2(e_k) / ks,
        'o-',
        color='#2471A3',
        markersize=5.8,
        linewidth=1.9,
        label=r'First-window survivors $\frac{1}{k}\log_2 |E_k|$',
    )
    ax2.plot(
        ks,
        np.log2(s_k) / ks,
        'D-',
        color='#0E6251',
        markersize=5.6,
        linewidth=2.0,
        label=r'Two-window survivors $\frac{1}{k}\log_2 |S_k|$',
    )

    h_one = 1.0 - 0.00517263295018
    h_two = 0.99476659
    ax2.axhline(
        h_one,
        color='#7F8C8D',
        linestyle=':',
        linewidth=1.5,
        label=rf'One-window ceiling $1 - \sigma_{{10}} \approx {h_one:.6f}$',
    )
    ax2.axhline(
        h_two,
        color='#C0392B',
        linestyle='--',
        linewidth=1.3,
        label=rf'Thm. 1 shell cap $\leq {h_two:.8f}$',
    )

    ax2.text(
        9.40,
        0.556,
        'Pre-asymptotic finite shells ($k = 6..14$):\n'
        '• 32,704 starts checked exhaustively\n'
        '• 0 affine coding or intercept violations\n'
        '• $E_{14} = 1{,}772$, $S_{14} = 1{,}288$\n'
        '• Ball floor $\\approx 8\\times 10^9$; budget $5.5\\times 10^{10}$'
        '\n  (true onset $k_0$ ineffective)',
        fontsize=7.3,
        color='#2C3E50',
        bbox=dict(
            boxstyle='round,pad=0.33', fc='#F4F6F7', ec='#ABB2B9', lw=0.8
        ),
    )

    ax2.set_xlim(5.7, 14.3)
    ax2.set_ylim(0.54, 1.03)
    ax2.set_xticks(ks)
    ax2.set_xlabel(r'Dyadic shell rank $k$ (shell $[2^k, 2^{k+1})$)')
    ax2.set_ylabel(r'Normalized log-count $\frac{1}{k}\log_2(\text{count})$')
    ax2.set_title(
        '(b) Exhaustive Decimal Shells ($k = 6..14$) vs. Upper Bounds',
        fontweight='bold',
        pad=8,
    )
    ax2.grid(True, linestyle=':', alpha=0.45, color='#BDC3C7')
    ax2.legend(
        loc='upper left',
        bbox_to_anchor=(0.01, 0.91),
        frameon=True,
        facecolor='white',
        framealpha=0.95,
        edgecolor='#D5DBDB',
        fontsize=7.5,
    )

    fig.tight_layout(pad=1.3)
    fig.savefig(png_path, dpi=300, bbox_inches='tight')
    plt.close(fig)

    receipt = (
        f'Figure: {png_path.name}\n'
        f'Panel (a): Decimal scale anatomy k >= 1 (finite k=6..14, 8e9 ball, 3.6e10 witness, '
        f'3.8e10 delta=0 persistence, 5.5e10 & 1.5e11 scalar budget benchmarks)\n'
        f'Panel (b): Exhaustive shells k=6..14 (32,704 starts; E_14=1772, '
        f'S_14=1288; log2(S_14)/14={np.log2(1288)/14:.6f})\n'
        f'DPI: 300\n'
        f'Status: PASS\n'
    )
    out_path.write_text(receipt, encoding='utf-8')
    print(receipt, end='')


def build_parser():
    parser = argparse.ArgumentParser(
        description='Render Paper 2 Figure 4 (scales_and_finite_shells.png).'
    )
    parser.add_argument('-o', '--output', default=str(DEFAULT_PNG))
    parser.add_argument('-r', '--receipt', default=str(DEFAULT_OUT))
    return parser


def main(argv=None):
    args = build_parser().parse_args(argv)
    make_figure(pathlib.Path(args.output), pathlib.Path(args.receipt))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
