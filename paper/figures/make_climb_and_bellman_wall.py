#!/usr/bin/env python3
"""Generate Figure 2: Eight-Stage Exponent Climb and the p_0 + p_1 = 1 Wall.

Draft 2 update: fixes bold mathtext rendering of (1,215x) in Panel A.
"""

import argparse
import pathlib

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
DEFAULT_PNG = HERE / 'climb_and_bellman_wall.png'
DEFAULT_OUT = HERE / 'climb_and_bellman_wall.out'


def make_figure(png_path, out_path):
    sigma10 = 0.0051726329501766

    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 10.0,
        'axes.titlesize': 10.8,
        'axes.labelsize': 10.0,
        'xtick.labelsize': 9.0,
        'ytick.labelsize': 9.0,
        'legend.fontsize': 7.8,
        'axes.spines.top': False,
        'axes.spines.right': False,
    })

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(12.6, 5.4), gridspec_kw={'width_ratios': [1.14, 1.0]}
    )
    fig.patch.set_facecolor('white')

    # --- Panel A: Marker-only log-scale dot plot of Delta = h - sigma_10 ---
    stages = [
        ('Stage 1: 2-level pot.\n(z = 1.00003, β = 0.80)',
         0.00517268295017 - sigma10, '#5D6D7E', 's'),
        ('25-state Bellman\n(z = 1.000888, β = 0.80)',
         0.0051764 - sigma10, '#2E86C1', 'o'),
        ('25-state + prefix trim\n' r'($t_{\mathrm{pre}} = 134/1129$)',
         0.0051972 - sigma10, '#2471A3', 'o'),
        ('25-state + soft lifts\n(β = 0.50, chart-only)',
         0.00519874 - sigma10, '#1B4F72', 'D'),
        ('Suffix retilt u = 3/25\n(z = 1.0010938, chart-only)',
         0.0052000 - sigma10, '#B9770E', '^'),
        ('60-state carry + trim\n(z = 1.002064, β = 0.504)',
         0.0052257 - sigma10, '#1E8449', 'P'),
        ('60-state carry + soft\n(z = 1.002064, β = 0.50)',
         0.0052310 - sigma10, '#148F77', 'P'),
        ('Paired-product headline\n(w = 0.973, 0.0052334)',
         0.0052334 - sigma10, '#0E6251', '*'),
    ]
    y_pos = np.arange(len(stages))
    for idx, (_, g, col, mk) in enumerate(stages):
        ax1.axhline(
            idx, color='#E5E8E8', linewidth=0.9, linestyle='--', zorder=1
        )
        ms = 11.5 if idx == 7 else 8.2
        ax1.plot(
            g,
            idx,
            marker=mk,
            color=col,
            markersize=ms,
            zorder=5,
            markeredgecolor='white',
            markeredgewidth=0.7,
        )

    wall = 3.001e-5
    ax1.axvline(
        wall, color='#C0392B', linestyle='--', linewidth=1.4, zorder=3
    )
    ax1.text(
        wall * 0.80,
        0.02,
        'Chart-only slice wall\n(< 3.001×10⁻⁵)',
        fontsize=7.6,
        color='#C0392B',
        fontweight='bold',
        ha='right',
        va='center',
        bbox=dict(
            boxstyle='round,pad=0.22', fc='#FDEDEC', ec='#C0392B', lw=0.7
        ),
    )

    ann_lbls = [
        '+5.00×10⁻⁸',
        '+3.77×10⁻⁶',
        '+2.46×10⁻⁵',
        '+2.61×10⁻⁵',
        '+2.74×10⁻⁵',
        '+5.31×10⁻⁵',
        '+5.84×10⁻⁵',
        '≈+6.077×10⁻⁵ (1,215×)',
    ]
    for idx, (_, g, col, _) in enumerate(stages):
        if idx == 0:
            x_txt, ha_txt = g * 1.9, 'left'
        elif idx >= 5:
            x_txt, ha_txt = wall * 0.80, 'right'
        else:
            x_txt, ha_txt = g * 0.62, 'right'
        ax1.text(
            x_txt,
            idx,
            ann_lbls[idx],
            fontsize=8.0,
            color=col,
            fontweight='bold',
            ha=ha_txt,
            va='center',
            bbox=dict(
                boxstyle='round,pad=0.14', fc='white', ec='none',
                alpha=0.92,
            ),
        )

    ax1.set_xscale('log')
    ax1.set_xlim(2e-8, 1.5e-4)
    ax1.set_ylim(-0.65, 7.65)
    ax1.set_yticks(y_pos)
    ax1.set_yticklabels([s[0] for s in stages], fontsize=8.0)
    ax1.set_xticks([1e-7, 1e-6, 1e-5, 1e-4])
    ax1.set_xlabel(
        r'Saving gain $\Delta = h - \sigma_{10}$ beyond one-window ceiling '
        r'[log scale]'
    )
    ax1.set_title(
        r'(a) Eight-Stage Decimal Two-Window Climb Beyond $\sigma_{10}$',
        fontweight='bold',
        pad=8,
    )
    ax1.grid(True, axis='x', linestyle=':', alpha=0.5, color='#BDC3C7')

    # --- Panel B: Zero-anchored odd-branch probabilities p_i(t) vs p_i(u) ---
    charts = np.arange(5)
    p_t = np.array([0.534416, 0.465584, 0.594884, 0.543506, 0.524559])
    p_u = np.array([0.538273, 0.461727, 0.605071, 0.548148, 0.526824])
    width = 0.36

    b1 = ax2.bar(
        charts - width / 2,
        p_t,
        width,
        color='#2471A3',
        edgecolor='#1B4F72',
        linewidth=0.9,
        label=r'Base tilt $t = 122/1129$ ($z_* \approx 1.000888$)',
    )
    b2 = ax2.bar(
        charts + width / 2,
        p_u,
        width,
        color='#1E8449',
        edgecolor='#0E6251',
        linewidth=0.9,
        label=r'Suffix retilt $u = 3/25$ (carry $z = 1.002064$)',
    )

    for bars in (b1, b2):
        for rect in bars:
            h_b = rect.get_height()
            ax2.text(
                rect.get_x() + rect.get_width() / 2,
                h_b + 0.012,
                f'{h_b:.3f}',
                ha='center',
                va='bottom',
                fontsize=7.3,
                color='#1B2631',
                rotation=90,
            )

    ax2.axhline(
        0.5, color='#7F8C8D', linestyle=':', linewidth=1.2,
        label='Fair parity $p = 0.5$',
    )

    ax2.annotate(
        'Exact Perron identity:\n'
        r'$p_0(t) + p_1(t) = 1$ for all $t > 0$' '\n'
        r'$\Rightarrow$ Hellinger affinity $= 1$ at $(0,1)$',
        xy=(0.5, 0.54),
        xytext=(0.15, 0.72),
        fontsize=7.7,
        color='#922B21',
        fontweight='bold',
        bbox=dict(
            boxstyle='round,pad=0.30', fc='#FDEDEC', ec='#C0392B', lw=0.8
        ),
        arrowprops=dict(arrowstyle='->', color='#C0392B', lw=1.1),
    )

    ax2.text(
        4.42,
        0.855,
        'Mismatch marker jump:\n'
        '• Chart-only ($t$): $1.000888$\n'
        '• Retilt ($u=3/25$): $1.0010938$\n'
        '• 60-state carry: $1.002064$',
        fontsize=7.6,
        color='#0E6251',
        ha='right',
        va='top',
        bbox=dict(
            boxstyle='round,pad=0.30', fc='#E8F8F5', ec='#0E6251', lw=0.8
        ),
    )

    ax2.set_xlim(-0.58, 4.58)
    ax2.set_ylim(0.0, 0.90)
    ax2.set_xticks(charts)
    ax2.set_xticklabels([
        'Chart 0\n($d=5$)',
        'Chart 1\n($d=1$)',
        'Chart 2\n($d=7$)',
        'Chart 3\n($d=3$)',
        'Chart 4\n($d=9$)',
    ], fontsize=8.3)
    ax2.set_ylabel('Odd-branch transition probability $p_i$')
    ax2.set_title(
        r'(b) Five-Chart Odd Probabilities & Exact $p_0+p_1=1$ Symmetry',
        fontweight='bold',
        pad=8,
    )
    ax2.grid(True, axis='y', linestyle=':', alpha=0.45, color='#BDC3C7')
    ax2.legend(
        loc='lower left',
        frameon=True,
        facecolor='white',
        framealpha=0.95,
        edgecolor='#D5DBDB',
        fontsize=7.6,
    )

    fig.tight_layout(pad=1.3)
    fig.savefig(png_path, dpi=300, bbox_inches='tight')
    plt.close(fig)

    receipt = (
        f'Figure: {png_path.name}\n'
        f'Panel (a): Marker-only 8-stage decimal climb beyond '
        f'sigma_10={sigma10:.14f}, chart-only slice wall 3.001e-5, '
        f'headline +6.0767e-5 (1215x certified Stage 1)\n'
        f'Panel (b): Zero-anchored 5-chart odd probabilities p_i(t) vs '
        f'p_i(u) with exact p_0+p_1=1 symmetry\n'
        f'DPI: 300\n'
        f'Status: PASS\n'
    )
    out_path.write_text(receipt, encoding='utf-8')
    print(receipt, end='')


def build_parser():
    parser = argparse.ArgumentParser(
        description='Render Figure 2 (climb_and_bellman_wall.png).'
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
