# Section-4 $P$-Matchings in Lean 4 (OP-1 & OP-4 of FORM-21120)

[![Verify Lean 4](https://github.com/sntntHb/section4-pmatchings-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/section4-pmatchings-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24811559.svg)](https://doi.org/10.5281/zenodo.24811559)

Machine-checked resolution in **pure Lean 4 (`v4.36.0`, zero external dependencies)** of **Open Questions OP-1 and OP-4** from Fenstermacher, Ganguly, Hedetniemi, and Laskar (*"$P$-Matchings in Graphs: A Brief Survey with Some Open Problems"*, [`arXiv:1805.03334`](https://arxiv.org/abs/1805.03334)) for all four remaining Section-4 matching parameters:

- **Closed-neighborhood independent matching number** $\beta_{\mathrm{cn}}(G)$ (`betaCn`)
- **Open-neighborhood independent matching number** $\beta_{\mathrm{on}}(G)$ (`betaOn`)
- **Edge-irredundant matching number** $\beta^{e}_{\mathrm{IR}}(G)$ (`betaEIR`)
- **Vertex-irredundant matching number** $\beta^{v}_{\mathrm{IR}}(G)$ (`betaVIR`)

Together with companion formalizations covering $\beta_b, \beta^{\ast}, \beta_{ac}$, this completes OP-1 and OP-4 across Section 4 of the survey.

---

## Main Results Verified in `Section4PMatchings.lean`

1. **OP-1 Sharp Upper Bounds & Comparison Chain (`Section4PMatchings.lean`):**
   - $\beta_{\mathrm{cn}}(G) \le \beta_{\mathrm{on}}(G) \le \beta_1(G) \le \lfloor n/2 \rfloor$ (`betaCn_le_betaOn`, `betaOn_le_beta1`, `beta1_le_half`)
   - $\beta^{v}_{\mathrm{IR}}(G) \le \beta^{e}_{\mathrm{IR}}(G) \le \beta_1(G)$ (`betaVIR_le_betaEIR`, `betaEIR_le_beta1`)
   - $\beta^{e}_{\mathrm{IR}}(G) \le \lfloor (n-1)/2 \rfloor$ for $n \ge 1$ (`betaEIR_le_half_pred`), $\beta^{e}_{\mathrm{IR}}(G) = 0$ for $n \le 2$ (`eIR_n_le_two`)
   - $\beta^{v}_{\mathrm{IR}}(G) \le \lfloor n/3 \rfloor$ for all $n \ge 0$ (`betaVIR_le_third`)
   - Sharpness families ($mK_2$, $K_n$, $\lfloor n/3 \rfloor P_3$) and finite + unbounded separations (`op1_concrete_separations`, `apexJoin_disjointK2_separation`, `apexJoin_disjointP3_separation`, `twinLeafClique_separation`).

2. **OP-4 Exact Nordhaus–Gaddum Bounds for `cnbr` & `onbr` (`cnbr_onbr_nordhaus_gaddum_exact`):**
   - Exact upper sum $2\lfloor n/2\rfloor$ and product $\lfloor n/2\rfloor^2$ (at $n=3$: sum $\le 2$, prod $\le 1$), exact lower sum $1$ for all $n \ge 2$ **except** the sporadic stronger bound $\beta_{\mathrm{on}}(G) + \beta_{\mathrm{on}}(\overline{G}) \ge 2$ at $n = 4$ (`onbr_ng_sum_four_sporadic`), minimum product $0$, and tight witness family $W_n$ for all $n \ge 4$ (`witnessCnOn_exact`).

3. **OP-4 Exact Nordhaus–Gaddum Bounds for `eIR` (`eIR_nordhaus_gaddum_exact`):**
   - $n \le 2$: sum $= 0$, prod $= 0$
   - $n = 3$: sum $= 1$, prod $= 0$ identically (`eIR_three_exact`)
   - $n \ge 4$: exact lower sum $\lfloor (n-1)/2 \rfloor$ (`eIR_ng_sum_lower`, attained by $K_n$), exact upper sum $2\lfloor (n-1)/2 \rfloor$ and product $\lfloor (n-1)/2 \rfloor^2$ (attained by $E_n$, `witnessEIR_exact`), and minimum product $0$.

4. **OP-4 Exact Feasible Region, Bounds, and Phase Transition for `vIR`:**
   - **Bipartite Cap & Exact Feasible Region (`vIR_feasible_necessity`, `vIR_feasible_sufficiency`, `vIR_feasible_iff`):** complete characterization of downward-closed realizable pairs $(\beta^v_{\mathrm{IR}}(G), \beta^v_{\mathrm{IR}}(\overline{G}))$ via Symmetric Family 1 (`vIRSymWitness`) and Asymmetric Family 2 (`vIRAsymWitness`).
   - **Exact Closed-Form Sum & Product (`vIR_ng_sum_exact`, `vIR_ng_prod_exact`):** exact min ($0$ via $K_n$) and closed-form tight maxima `virMaxSum n` and `virMaxProd n` for all $n \ge 0$.
   - **Asymmetric Phase Transition (`vir_asymmetric_phase_transition`):** asymmetric Family 2 first strictly beats symmetric Family 1 in both sum ($12 < 13$) and product ($36 < 40$) at $n = 24$, and strictly dominates for every $n \ge 39$.

---

## Verification

### Lean 4.36.0 Machine Check
```bash
lean Section4PMatchings.lean
```
Zero imports (`leanprover/lean4:v4.36.0` core only), zero errors, zero warnings, standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

### Independent Exhaustive Python Audit
```bash
python verify_all.py
```
Exhaustively checks all $33{,}868$ labeled simple graphs on $n = 0..6$ alongside parametric checks of $W_n$, $E_n$, Family 1, Family 2, OP-1 separations, and $M_+(n), M_\times(n)$ through $n = 200$.

---

## Citation
- **Version DOI (`v1.0.0`):** [`10.5281/zenodo.24811559`](https://doi.org/10.5281/zenodo.24811559)
- **Concept DOI (all versions):** [`10.5281/zenodo.24811558`](https://doi.org/10.5281/zenodo.24811558)
- **Metadata:** [CITATION.cff](./CITATION.cff)
