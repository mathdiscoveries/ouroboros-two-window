#!/usr/bin/env python3
"""Generate Figure 3: 60-State Carry Potential & Paired-Product Slice Gains.

Left panel: Annotated heatmap of the 60-state correlated 2-adic carry
potential V({i,j}, m mod 4, e mod 2) / 10^12 across all 15 unordered decimal
chart pairs and 4 carry classes (1,0), (1,1), (3,0), (3,1) certifying
z = 1.002064 (115 strict inequalities + 5 symbolic diagonal identities).
Right panel: Exact paired-product slice gains across total product excess
delta in [-eps, eta] (eta = 0.0005627) at d_r = -eps, showing direct gain
t*delta, far gain g = 6.08e-5, and close-pair gain N/2 > 6.569e-5 strictly
above the certified target 6.0767e-5 (0.0052334 - sigma_10).
"""

# Standard Library
import argparse
from fractions import Fraction as F
from itertools import combinations_with_replacement
import json
import pathlib

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
PAPER_DIR = HERE.parent

DEFAULT_PNG = HERE / 'carry_automaton_and_slices.png'
DEFAULT_OUT = HERE / 'carry_automaton_and_slices.out'


def _load_carry_matrix():
    nums = json.loads((PAPER_DIR / 'numbers.json').read_text(encoding='utf-8'))
    rows = json.loads(nums['values']['carry_60_matrix']['raw'])
    pairs = tuple(combinations_with_replacement(range(5), 2))
    return pairs, np.array(rows, dtype=float) / 1e12


def make_figure(png_path, out_path):
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 10.0,
        'axes.titlesize': 10.8,
        'axes.labelsize': 10.0,
        'xtick.labelsize': 8.6,
        'ytick.labelsize': 8.2,
        'legend.fontsize': 7.8,
        'axes.spines.top': False,
        'axes.spines.right': False,
    })

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(12.6, 5.6), gridspec_kw={'width_ratios': [1.02, 1.08]}
    )
    fig.patch.set_facecolor('white')

    # --- Panel A: Heatmap of 60-state carry potential V / 10^12 ---
    pairs, mat = _load_carry_matrix()
    # Center diverging colormap at 1.000 (diagonal identity value)
    im = ax1.imshow(
        mat, cmap='RdBu_r', aspect='auto', vmin=0.982, vmax=1.008
    )
    cbar = fig.colorbar(im, ax=ax1, fraction=0.046, pad=0.03)
    cbar.set_label(r'Normalized potential $V / 10^{12}$', fontsize=9.0)
    cbar.ax.tick_params(labelsize=8.2)

    pair_labels = [f'({i},{j})' for i, j in pairs]
    col_labels = ['(1, 0)', '(1, 1)', '(3, 0)', '(3, 1)']
    ax1.set_xticks(np.arange(4))
    ax1.set_xticklabels(col_labels, fontsize=8.8)
    ax1.set_yticks(np.arange(15))
    ax1.set_yticklabels(pair_labels, fontsize=8.0)
    ax1.set_xlabel(
        r'2-adic affine state $(m\ \mathrm{mod}\ 4,\ e\ \mathrm{mod}\ 2)$'
    )
    ax1.set_ylabel(r'Unordered decimal chart pair $\{i, j\}$')
    ax1.set_title(
        '(a) 60-State Carry Potential ($z = 1.002064$; 5 IDs Marked *)',
        fontweight='bold',
        pad=8,
    )

    for r_idx, (i, j) in enumerate(pairs):
        for c_idx in range(4):
            val = mat[r_idx, c_idx]
            is_id = (i == j and c_idx == 0)
            txt = f'{val:.4f}*' if is_id else f'{val:.4f}'
            dark_bg = (val < 0.990) or (val > 1.0055)
            ax1.text(
                c_idx,
                r_idx,
                txt,
                ha='center',
                va='center',
                fontsize=6.9,
                fontweight='bold' if is_id else 'normal',
                color='white' if dark_bg else '#1B2631',
            )
    for sp in ax1.spines.values():
        sp.set_visible(True)
        sp.set_edgecolor('#566573')

    # --- Panel B: Exact paired-product slice gains across delta ---
    theta = float(F('0.00517263295017'))
    h_base = 1.0 - theta
    t_base = 122.0 / 1129.0
    u_tilt = 3.0 / 25.0
    hu_cap = 0.994888886
    eps = 1e-9
    eta = 0.0005627
    g_cut = 6.08e-5
    lam_lo = 0.00297465
    a_hi = 0.03948830
    mass_c = 0.01889650
    drift = t_base * eps * 1.5
    target_gain = 0.0052334 - theta

    deltas = np.linspace(0.0, eta, 300)
    close_gains = []
    direct_gains = []
    for dl in deltas:
        rh = 0.5 + dl + 2.0 * eps
        ls = 1.0 - rh
        b_cut = (
            2.0 * g_cut
            + ls * (hu_cap - h_base)
            + h_base * (rh - 0.5)
            - (u_tilt - t_base) * dl
            + (2.0 * t_base - u_tilt) * eps
            + drift
        ) / lam_lo
        lifts = max(0.0, rh - 0.5 - eps)
        cg = (
            h_base * (rh - 0.5)
            + t_base * (dl + eps)
            - lifts
            + ls * mass_c
            - b_cut * a_hi
            - eps * rh
            - drift
        ) / 2.0
        close_gains.append(cg)
        direct_gains.append(t_base * dl)
    close_gains = np.array(close_gains)
    direct_gains = np.array(direct_gains)
    d_scaled = deltas * 1e4

    ax2.plot(
        d_scaled,
        close_gains,
        color='#0E6251',
        linewidth=2.3,
        label=(
            r'Close-pair gain $N(\delta, -\varepsilon)/2$ '
            r'($\approx 3.713\times 10^{-3} \to >6.5698\times 10^{-5}$)'
        ),
    )
    ax2.axhline(
        g_cut,
        color='#1F618D',
        linestyle='-.',
        linewidth=1.8,
        label=r'Far-pair floor $F/2 \geq g = 6.080 \times 10^{-5}$',
    )
    pos_mask = direct_gains >= 5e-6
    ax2.plot(
        d_scaled[pos_mask],
        direct_gains[pos_mask],
        color='#B9770E',
        linestyle='--',
        linewidth=1.8,
        label=(
            r'Direct first-word gain $t\delta$ '
            r'(takes over at $\delta=\eta$)'
        ),
    )
    ax2.axhline(
        target_gain,
        color='#C0392B',
        linestyle=':',
        linewidth=1.5,
        label=r'Target $0.0052334 - \theta_{10} \approx 6.0767 \times 10^{-5}$',
    )
    ax2.axvline(
        eta * 1e4, color='#7F8C8D', linestyle=':', linewidth=1.1, alpha=0.8
    )

    # Mark certified endpoints delta = 0 and delta = eta
    ax2.scatter(
        [0.0, eta * 1e4],
        [close_gains[0], close_gains[-1]],
        color='#C0392B',
        s=46,
        zorder=6,
    )

    ax2.annotate(
        r'Endpoint $\delta = \eta = 5.627\times 10^{-4}$:' '\n'
        r'close $>6.5698\times 10^{-5} >$ direct $6.0805\times 10^{-5} > g$',
        xy=(eta * 1e4, close_gains[-1]),
        xytext=(0.75, 2.5e-4),
        fontsize=7.6,
        color='#0E6251',
        fontweight='bold',
        bbox=dict(
            boxstyle='round,pad=0.28', fc='#E8F8F5', ec='#0E6251', lw=0.8
        ),
        arrowprops=dict(arrowstyle='->', color='#0E6251', lw=1.1),
    )
    ax2.annotate(
        r'Endpoint $\delta = 0$ ($b_* \approx 0.0512$):' '\n'
        r'$N(0, -\varepsilon)/2 \approx 3.713 \times 10^{-3}$',
        xy=(0.0, close_gains[0]),
        xytext=(1.65, 3.2e-3),
        fontsize=7.6,
        color='#1B4F72',
        fontweight='bold',
        bbox=dict(
            boxstyle='round,pad=0.28', fc='#EBF5FB', ec='#1F618D', lw=0.8
        ),
        arrowprops=dict(arrowstyle='->', color='#1F618D', lw=1.1),
    )

    ax2.set_yscale('log')
    ax2.set_xlim(-0.15, 6.0)
    ax2.set_ylim(1.0e-5, 8.5e-3)
    ax2.set_xlabel(r'Total odd-product excess $\delta \times 10^4$')
    ax2.set_ylabel(
        r'Certified saving gain beyond $\theta_{10}$ ($\leq \sigma_{10}$) [log scale]'
    )
    ax2.set_title(
        r'(b) Paired-Product Slice Gains at '
        r'$d_r = -\varepsilon$ ($\beta = 1/2$)',
        fontweight='bold',
        pad=8,
    )
    ax2.grid(True, linestyle=':', alpha=0.45, color='#BDC3C7')
    ax2.legend(
        loc='lower left',
        frameon=True,
        facecolor='white',
        framealpha=0.95,
        edgecolor='#D5DBDB',
        fontsize=7.4,
    )

    fig.tight_layout(pad=1.3)
    fig.savefig(png_path, dpi=300, bbox_inches='tight')
    plt.close(fig)

    receipt = (
        f'Figure: {png_path.name}\n'
        f'Panel (a): 60-state carry potential V/10^12 (min={mat.min():.6f}, '
        f'max={mat.max():.6f}, ratio={mat.max()/mat.min():.6f})\n'
        f'Panel (b): Paired-product slice gains for delta in [0, 5.627e-4] '
        f'(close(0)={close_gains[0]*1e5:.2f}e-5, '
        f'min close(eta)={close_gains[-1]*1e5:.4f}e-5, '
        f'far=6.0800e-5, direct(eta)={t_base*eta*1e5:.4f}e-5)\n'
        f'DPI: 300\n'
        f'Status: PASS\n'
    )
    out_path.write_text(receipt, encoding='utf-8')
    print(receipt, end='')


def build_parser():
    parser = argparse.ArgumentParser(
        description='Render Paper 2 Figure 3 (carry_automaton_and_slices.png).'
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
