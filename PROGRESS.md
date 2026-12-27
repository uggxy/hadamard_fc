# PROGRESS.md — dated log

## 2026-12-20 — Stage 1: setup
- Installed (by elan, automatically) Lean 4.37.1. `lake init hadamard_fc math` run in project root;
  Mathlib pinned to `v4.37.1`; `lake exe cache get` OK (9211 files); `lake build` succeeds on the template.
- Read the whole paper (text extracted with pypdf in a throwaway venv in the scratchpad; nothing installed system-wide).
- Wrote CONVENTIONS.md, BLUEPRINT.md, PROGRESS.md.
- Checked Mathlib: no fractional calculus; Beta integral present (`Complex.betaIntegral`,
  `Complex.Gamma_mul_Gamma_eq_betaIntegral`, `betaIntegral_eq_Gamma_mul_div`).
- Verified the operator in the task brief against (3.13)–(3.14) and constants A, B, ω, ω̄, M, W1, W2, Ξ
  against §3: they agree (Ξ re-derived from the Step II estimates).
- Paper observations (do not contradict the brief; recorded in BLUEPRINT "Paper notes"): see there.

## Blocked / open
- lean-lsp-mcp not available: needs `uv`/`uvx` (not installed). Open question.
- draft of BLUEPRINT.md (esp. design decisions D1–D5) before Phase 1.

## 2026-12-21 — Stage 1 (cont.): Phase 1 lemmas 1.1–1.3, 1.9
- rlInt finalized by we (matches Def 2.1). Two requirements adopted: (1) integrability lemma 1.1 proved
  first and used everywhere; (2) every rlInt lemma assumes a ≤ t. hadInt (2.0) to be defined directly
  (not via exp); transfer is a separate theorem.
- DONE: 1.1 `rlKernel_intervalIntegrable`, `rlIntegrand_intervalIntegrable`; 1.2 `rlInt_add/sub/const_mul/neg`;
  1.3 `rlInt_self`; 1.9 `rlInt_one`. All compile; axioms check pending (do at Phase 1 close).
- Next: 1.6 power rule (RLPower, needs kernel integral + Beta), then 1.4/1.5 (RLBound), 1.7 (RLCont), 1.8 (RLSemigroup).

## 2026-12-21 — Phase 1 lemmas 1.4, 1.5, 1.6
- DONE 1.5 `rlInt_abs_le`, 1.4 `rlInt_abs_le_of_le` (hC unused — kernel nonneg suffices), helper `integral_rlKernel`.
- DONE 1.6: `realBetaIntegral` (bridged complex→real via integral_ofReal/ofReal_cpow/Gamma_ofReal) and
  `rlInt_rpow` (substitution s=(t-a)x+a via integral_comp_mul_add, then real Beta). NOTE: rlInt_rpow uses
  `a < t` (strict); at a=t with α+β=1 the closed form gives 0^0=1 ≠ 0. All downstream uses are strict.
- Remaining Phase 1: 1.7 continuity (RLCont, hard), 1.8 semigroup (RLSemigroup, Fubini+Beta, hardest).

## 2026-12-21 — Phase 1 lemma 1.7 (continuity)
- DONE 1.7 `rlInt_continuousOn` via helper `rlInt_eq_unitInterval` (substitution to [0,1]) + dominated
  convergence (`continuousWithinAt_of_dominated_interval`), dominated by (1-x)^(α-1)·M.
  - Gotcha: `IsCompact.exists_bound_of_continuousOn'` hangs (whnf timeout) on instance resolution;
    used `isCompact_Icc.bddAbove_image hf.abs` instead.
  - `hab : a ≤ b` turned out unused (continuity vacuous on empty Icc); dropped it. Signature now
    `rlInt_continuousOn (hα) (hf)`.
- DECISION: 1.8 semigroup (I^α I^β = I^{α+β}) DEFERRED. It is NOT used by the operator F, the Lipschitz
  estimate, existence/uniqueness (Phase 3) or Ulam–Hyers stability (Phase 4) — those need only linearity,
  the sup bound, continuity, and the boundary bound. Semigroup is only conceptually needed for Phase 5
  (Lemma 3.1). Will return to it before/within Phase 5. Not blocked, just reprioritized.
- Phase 1 status: 1.0–1.7, 1.9 DONE; 1.8 deferred. Ready to start Phase 2 (Hadamard integral).

## 2026-12-21 — Phase 1 axiom check
- #print axioms on all Phase-1 results: each depends only on [propext, Classical.choice, Quot.sound].
  No sorry, no custom axioms. Phase 1 meets the "done" criterion. (1.8 semigroup still deferred.)

## 2026-12-21 — Phase 2 (Hadamard integral)
- DONE 2.0 hadInt def; 2.1 transfer `hadInt_eq_rlInt`/`hadInt_eq_rlInt'`; 2.2 continuity; 2.3 sup bound;
  2.4 linearity (add/sub/const_mul/neg); 2.5 hadInt_one + hadInt_self; 2.6 power rule `hadInt_rpow_log`.
  All via transfer (no duplicated proofs). All axiom-clean (propext/Choice/Quot only).
- Transfer proof used `integral_image_eq_integral_abs_deriv_smul` (1-D change of variables, needs only
  measurability + HasDerivWithinAt + InjOn) — so NO continuity hypothesis on f needed (contra the
  anticipated need). Supporting: `exp_image_Icc`, `integral_Icc_eq_integral_Ioc`, `integral_of_le`.
- 2.8 boundary RL bound = `rlInt_abs_le_of_le` at a=1 (no new lemma).
- 2.7 Hadamard semigroup deferred alongside RL semigroup 1.8 (Phase 5 only).
- 2.9 |A|≤ω, |B|≤ω̄ deferred to Phase 3.0 (where constants A,B,ω,ω̄ are defined).
- Phase 2 essentially complete. Next: Phase 3.0 — define constants (γ,A,B,Δ,ω,ω̄,M,W1,W2,Ξ) [MAIN],
  prove 2.9, then operator Φ [MAIN].

## 2026-12-21 — Phase 3.0 constants + Lemma 2.9
- DONE 3.0: `BVPData` structure (finalized; hα₂/hβ₂ confirmed real fields) and all constants
  γ₁ γ₂ A B Δ ω ωbar M W₁ W₂ Ξ (Ξ takes L L̄; theorems will assume 0≤L, 0≤L̄). Δ≠0 kept as separate hyp.
- DONE 2.9: `abs_A_le_ω`, `abs_B_le_ωbar` via helper `abs_rlInt_logpow_le` (integrand ≤1 on [1,e] from
  0≤log s≤1 and 0≤γ-1) + RL sup bound. Also `one_le_γ₁`, `one_le_γ₂` (γ-1 = (α-1)+β(2-α) ≥ 0).
- All axiom-clean. Next: define operator Φ (MAIN) — show statement to us before proving.

## 2026-12-23 — Phase 3.1 (operator Φ) + Phase 3.4 (norm bound)
- DONE 3.1: `X₁ X₂ Φ₁ Φ₂ F₁ F₂` in `OpDef.lean` (finalized by we; signs, A·X₂/B·X₁ pairings,
  RL boundary integrals and ᴴI¹=hadInt 1 all confirmed against (3.13)–(3.14)).
- DONE 3.4 in `OpBound.lean`, the separate-coefficient bound (D6), axiom-clean:
  - building blocks: `log_rpow_le_one`, `abs_hadInt_le` (|ᴴI^α f t| ≤ B/Γ(α+1) on [1,e], absorbs
    (log t)^α≤1), `abs_hadInt_one_le` (ᴴI¹ case, bound B since Γ(2)=1).
  - helpers: `continuousOn_kHadSub`/`abs_kHadSub_le` (the inner map `k·ᴴI¹w₁−ᴴI^a w₂`),
    `abs_sum_rlInt_le` (generic boundary-sum bound → Bw·Σ|cᵢ|(pᵢ−1)^ρᵢ/Γ(ρᵢ+1)),
    `ω_nonneg`, `ωbar_nonneg`.
  - `abs_X₁_le`: |X₁| ≤ a₁ + ω·a₂;  `abs_X₂_le`: |X₂| ≤ a₂ + ω̄·a₁  (a₁=|k₁|Bu+Bh₁/Γ(α₁+1), etc.).
  - `abs_Φ₁_le` (hΔ:Δ≠0): |Φ₁ t| ≤ M·a₁ + W₁·a₂ on [1,e];  `abs_Φ₂_le`: |Φ₂ t| ≤ M·a₂ + W₂·a₁.
    Final arithmetic collapses (1+ωω̄)/|Δ|+1 = M, 2ω/|Δ| = W₁ via `field_simp; ring` (|Δ|≠0).
- Mathlib note: triangle inequality here is `abs_add_le` (|a+b|≤|a|+|b|); `abs_add` is a DIFFERENT
  lemma (|a|≤|b|+|b+a|). `abs_sub a b : |a-b|≤|a|+|b|` works as expected.
- `lake build` passes (18471 jobs). Next: 3.2 (linearity of Φ) and 3.3 (continuity of Φ₁/Φ₂),
  then package F as self-map of Pair and the contraction (3.7/3.8). Every F theorem assumes hΔ.

## 2026-12-23 — Phase 3.2 (linearity / difference identities of Φ)
- DONE 3.2 in `OpLinear.lean`, axiom-clean:
  - `rlInt_congr` (hat : a≤t): `rlInt` sees only `f|[a,t]` — via `intervalIntegral.integral_congr`
    + `Set.uIcc_of_le`.
  - `rlInt_kHadSub_sub`: difference identity for the inner boundary map `k·ᴴI¹w − ᴴI^a h`,
    `I^ρ[k ᴴI¹(w−w') − ᴴI^a(h−h')] = I^ρ[…w,h] − I^ρ[…w',h']`. Proof: `rlInt_sub` to merge the
    two RL integrals, then `rlInt_congr` + pointwise `hadInt_sub` on [1,s] (s≥1). This is where
    the s<1 junk-value problem is sidestepped: equality only needed on [1,p].
  - `X₁_sub`, `X₂_sub`: `Xᵢ p − Xᵢ q = Xᵢ (p−q)` (p−q componentwise `fun s => · s − · s`). Proof:
    `hadInt_sub` on the two boundary terms at e, `rlInt_kHadSub_sub` under `Finset.sum_sub_distrib`
    for the sum, then `unfold Xᵢ; rw; ring`.
  - `Φ₁_sub`, `Φ₂_sub` (t∈[1,e]): `Φᵢ p t − Φᵢ q t = Φᵢ (p−q) t`. Proof: `← X₁_sub`, `← X₂_sub`,
    `hadInt_sub` at t, `unfold Φᵢ; rw; ring`.
- All 8 inputs carry `ContinuousOn · (Icc 1 e)`; restricted to [1,t]/[1,θ] by `.mono`.
- `lake build` passes. Next: 3.3 (continuity of Φ₁/Φ₂ on [1,e], needs rlInt/hadInt continuity for
  the composed inner map) to package F as a self-map of `Pair`; then contraction (3.7/3.8).

## 2026-12-23 — Phase 3.3 (continuity of Φ on [1,e])
- DONE 3.3 in `OpCont.lean`, axiom-clean: `Φ₁_continuousOn`, `Φ₂_continuousOn`
  (`ContinuousOn (Φᵢ u v h₁ h₂) (Icc 1 e)`), plus helper `continuousOn_logpow`
  (`fun t => (log t)^(γ-1)` cont. on [1,e] for γ≥1, via `ContinuousOn.rpow_const` + `Or.inr 0≤γ-1`).
  Key observation: `X₁,X₂` are constants in `t`, so `Φᵢ` = `(log t)^{γ-1}/Δ·(const)` −
  `kᵢ·ᴴI¹·(t)` + `ᴴI^{αᵢ}·(t)`; each piece continuous via `hadInt_continuousOn` (2.2) and
  `div_const`/`mul_const`/`const_mul`. Only needs continuity of the two functions actually appearing
  in Φᵢ (`Φ₁` needs `hu,hh₁`; `Φ₂` needs `hv,hh₂`).
- `lake build` passes. Phase 3.2/3.3/3.4 of the Φ-layer are complete. Next MAIN item: package F as a
  self-map of `Pair = WithLp 1 (C(Icc 1 e,ℝ) × C(Icc 1 e,ℝ))` (3.5, covers the
  Lean statement) using `Set.IccExtend` + these continuity lemmas; then 3.7 Lipschitz (combine
  Φᵢ_sub + abs_Φᵢ_le + (H2)) and 3.8 fixed point (ContractingWith). Every F theorem assumes hΔ.

## 2026-12-23 — Phase 3.5/3.6 (F as self-map of Pair) [MAIN]
- We finalized the packaging with 2 changes: (H1) is ContinuousOn of the uncurried f on
  `Icc 1 e ×ˢ univ` (NOT global Continuous — global would exclude paper examples with a log t
  factor, since Real.log is discontinuous at 0); (H2) quantifies t ∈ Icc 1 e only. Also requested a
  MAIN validation theorem (boundary conditions at a fixed point) — statement to be shown next.
- DONE 3.5/3.6 in `OpSelfMap.lean`, axiom-clean: `Cf = C(Icc 1 e,ℝ)`, `Pair = WithLp 1 (Cf×Cf)`
  (sum norm via `WithLp.prod_norm_eq_of_L1`; `CompleteSpace` via `instProdCompleteSpace` +
  `CompleteSpace Cf`), `ext = Set.IccExtend one_le_exp_one` (cont. `Continuous.Icc_extend'`, agrees
  `Set.IccExtend_of_mem`), `JointCont` = (H1). `Fop = WithLp.toLp 1 (F₁cm, F₂cm)`; `F₁cm`/`F₂cm`
  build the component `ContinuousMap`s, continuity from `Φᵢ_continuousOn` + `continuousOn_comp_nonlin`
  (`hf.comp (id.prodMk (ext.prodMk ext))`). `Fop_fst_apply`/`Fop_snd_apply` are `rfl` simp lemmas.
- Mathlib notes: product continuity lemma is `ContinuousOn.prodMk` (not `.prod`);
  `continuousOn_iff_continuous_domRestrict` (old `_restrict` deprecated); `ext` must be `noncomputable`.
- `lake build` passes. Next: show validation theorem statement (MAIN), then 3.7 (Lipschitz via
  Φᵢ_sub + abs_Φᵢ_le + H2) and 3.8 (ContractingWith fixed point). Every F theorem assumes hΔ.

## 2026-12-23 — Phase 3.7/3.8 (Banach) + 3.9 (validation) [MAIN]
- H1/H2 finalized : `JointCont f` = ContinuousOn (uncurried f) on `Icc 1 e ×ˢ univ`;
  `LipOn f L` = `∀ t∈[1,e], ∀ x₁x₂y₁y₂, |f t x₁ y₁ − f t x₂ y₂| ≤ L(|x₁−x₂|+|y₁−y₂|)`.
- DONE 3.7 `Fop_lipschitz` (OpBanach.lean), axiom-clean: `‖Fop p − Fop q‖ ≤ Ξ‖p−q‖`.
  Proof: sum norm (`WithLp.prod_norm_eq_of_L1`), each component sup-bounded by `ContinuousMap.norm_le`
  + pointwise `Φᵢ_sub` (3.2) then `abs_Φᵢ_le` (3.4) with Bu=‖p.fst−q.fst‖, Bv=‖p.snd−q.snd‖,
  Bh₁=L(Bu+Bv), Bh₂=L̄(Bu+Bv); final combine via exact slack identity
  `Ξ(Bu+Bv) − (RHS1+RHS2) = |k₁|(M+W₂)Bv + |k₂|(M+W₁)Bu ≥ 0` (`field_simp; ring` + `linarith`).
  Helpers `M_nonneg`, `W₁_nonneg`, `W₂_nonneg`.
- DONE 3.8 `exists_unique_fixedPoint` (OpBanach.lean), axiom-clean: `Ξ<1` ⇒ `∃! p, Fop p = p`.
  `K := Ξ.toNNReal`, `LipschitzWith.of_dist_le_mul` from 3.7, `ContractingWith` (K<1 via coe),
  `fixedPoint_isFixedPt` + `fixedPoint_unique'`. Helper `Ξ_nonneg`.
- DONE 3.9 `fixedPoint_boundary` (OpValidation.lean), axiom-clean: the 4 boundary identities (1.2).
  Pure-algebra cores `boundary_alg`/`boundary_alg₂` (`field_simp; linear_combination hXS − X·hAB`,
  using Δ=1−AB). u(1)=0/v(1)=0 via `(log 1)^(γ−1)=0` (needs `sub_one_γ_pos`, strict since α>1) +
  `hadInt_self`. u(e),v(e): rewrite inner map by the OTHER fixed-point eqn (`rlInt_congr`), split
  (`rlInt_sub`,`rlInt_const_mul`), sum to `C·A − T`, then `boundary_alg`.
- Mathlib notes: triangle ineq `abs_add_le`; product cont `ContinuousOn.prodMk`; sup bound
  `ContinuousMap.norm_le`; `WithLp.fst`/`.snd` (not Prod.fst); fixed-pt eqn extraction must rewrite
  inside a `have` (goal-side `WithLp` defeq times out). Finset: `sum_sub_distrib`, `mul_sum`.
- `lake build` passes (18481 jobs). **Phase 3 COMPLETE** (operator, contraction, existence–uniqueness,
  boundary validation). Next: Phase 4 (Ulam–Hyers, using the (1−Ξ) constants c_f, c_g).

## 2026-12-24 — Phase 4.1/4.1b/4.2 (Ulam–Hyers stability, integral form) [MAIN]
- Tagged Phase 3 as `v0.1-phase3` (annotated, on 94f1d44).
- DONE 4.1 `ulamHyers` (OpStability.lean), axiom-clean: approx. solution `p` with continuous `ν₁,ν₂`,
  `|νᵢ|≤εᵢ`, satisfying `x=Φ₁(x,y,f+ν₁,g+ν₂)`, `y=Φ₂(…)` pointwise on `[1,e]` ⇒ `‖p−q‖≤c_f·ε₁+c_g·ε₂`
  for any fixed point `q`. Constants `c_f=(M+W₂)/((1−Ξ)Γ(α₁+1))`, `c_g=(M+W₁)/((1−Ξ)Γ(α₂+1))` as
  `noncomputable def`s. Proof: `p−Fop p` components `=Φᵢ(0,0,ν₁,ν₂)` via `Φᵢ_sub`
  (u,v slots cancel), `abs_Φᵢ_le` with Bu=Bv=0,Bh₁=ε₁,Bh₂=ε₂ ⇒ sum-norm bound
  `(M+W₂)ε₁/Γ₁+(M+W₁)ε₂/Γ₂`; a-posteriori `(1−Ξ)‖p−q‖≤‖p−Fop p‖` from `Fop_lipschitz`+`norm_add_le`,
  divide by `1−Ξ>0` (`le_div_iff₀`), identify constant (`unfold c_f c_g; field_simp; ring`).
- DONE 4.1b `ulamHyers_exists` (paper Def. 2.9 form): `∃! q, Fop q=q ∧ ‖p−q‖≤c_f ε₁+c_g ε₂` via
  `exists_unique_fixedPoint` + `ulamHyers`.
- DONE 4.2 `generalizedUlamHyers`: `Continuous (fun e=>c_f e.1+c_g e.2) ∧ (…)(0,0)=0 ∧ bound`.
- CRITICAL whnf gotcha: `htri.trans (add_le_add_left hlip _)` TIMED OUT (whnf 200k→1M) — inferring the
  `_` with a `.trans` expected type forces defeq normalization of the big `Fop` term (continuity
  proofs). FIX: `linarith [htri, hlip]` (treats the norm expressions as opaque atoms, no whnf).
  Same lesson as the OpValidation `isDefEq` timeout: never let unification drive through a `Fop`
  subterm; feed facts to linarith/rewrite by name instead. Also: component identity
  `(p−Fop p).fst t = p.fst t − (Fop p).fst t` must go via `WithLp.sub_fst` + `sub_apply` (NOT `rfl`,
  which whnf's Fop). `le_div_iff`→`le_div_iff₀`. `rw [c_f]`→`unfold c_f` (def, not an eq).
- All axiom-clean ([propext, Classical.choice, Quot.sound]); `lake build` passes (18483 jobs).
- Next: Phase 4.3 Ulam–Hyers–Rassias — re-extract paper (H3) + Def. 2.11–2.14 / Thm 4.2, show the
  Lean statement to us before proving.

## 2026-12-24 — Phase 4.3/4.3b (Ulam–Hyers–Rassias, integral form) [MAIN]
- Re-extracted paper (pypdf, throwaway venv, `-I`, scratchpad): Defs 2.9–2.12, ineqs (2.1)–(2.3),
  (H3), Thm 4.2. Recorded the UHR dimensional inconsistency + "ϵ>1" typo as PAPER_ISSUES #5.
- We chose the sup-norm `φ(e)` formulation (uses only the "φ increasing" part of (H3); the
  `ᴴI^α φ ≤ λ_φ φ` integral condition is not needed in sup-norm — it only serves the paper's
  inconsistent pointwise `φ(t)` bound).
- DONE 4.3 `ulamHyersRassias` (OpStability.lean), axiom-clean: `|νᵢ|≤εᵢ·φᵢ` (ineq (2.3)), each
  `φᵢ : MonotoneOn [1,e]` ⇒ `‖p−q‖ ≤ c_f·ε₁·φ₁(e) + c_g·ε₂·φ₂(e)`. Proof: `|νᵢ s| ≤ εᵢ φᵢ s ≤ εᵢ φᵢ(e)`
  (monotone, `mul_le_mul_of_nonneg_left`), `0 ≤ εᵢφᵢ(e)` from `abs_nonneg` at `s=e`, then `ulamHyers`.
- DONE 4.3b `generalizedUlamHyersRassias` (Def. 2.12, `ε=1`): `|νᵢ|≤φᵢ` ⇒
  `‖p−q‖ ≤ c_f·φ₁(e)+c_g·φ₂(e)` via `ulamHyersRassias` at `ε₁=ε₂=1` + `simpa [one_mul]`.
- All axiom-clean; `lake build` passes (18483 jobs). **Phase 4 COMPLETE** (UH, generalized UH, UHR,
  generalized UHR — all integral/sup-norm form).
- Next: Phase 5 — Hilfer–Hadamard derivative + Lemma 3.1. First resolve the deferred semigroups
  (1.8 RL, 2.7 Hadamard) and DISCUSS the function space with we (AC²_δ regularity; PAPER_ISSUES #4).

## 2026-12-24 — v0.2 release housekeeping (no new math)
- Tagged `v0.2-phase4` (annotated, on 4e0eabb).
- BLUEPRINT.md: added a write-up note that `ulamHyersRassias` is the sup-norm form (reduces to UH
  with `εᵢ·φᵢ(e)`); a pointwise `|x(t)−u(t)| ≤ c·εᵢ·φᵢ(t)` version using the full (H3) is optional
  future work.
- Targeted imports: replaced the single `import Mathlib` (in RLDef.lean) with per-file targeted
  imports at their natural owners — RLDef: Tactic, Gamma.Basic, Pow.Real, Log.Basic,
  IntervalIntegral.Basic; RLPower: Gamma.Beta; OpSelfMap: Normed.Lp.ProdLp, ContinuousMap.Compact,
  Order.ProjIcc; OpBanach: MetricSpace.Contracting. Derived the surface with the `minImports` linter
  (note: it under-reports notation/instance imports — e.g. missed WithLp/ContinuousMap — so the set
  was verified by a full build, not trusted blindly). `lake build` green: **7431 jobs (was 18483)**.
  Residual advisory warnings remain (specific Mathlib modules are module-system files; same class of
  warning `import Mathlib` produced) — full opt-in to Lean's `module` system is deferred (would need
  `public import` throughout to preserve the re-export chain).
- All six results re-checked axiom-clean after the import change ([propext, Classical.choice,
  Quot.sound]).
- README.md: rewrote the template stub into a real README (description, what's formalized, paper→Lean
  map, build instructions, PAPER_ISSUES summary, repo layout).
- CI: simplified `.github/workflows/lean_action_ci.yml` to a focused `lake build` via
  `leanprover/lean-action@v1` (dropped the Pages/docgen step, narrowed permissions, added
  concurrency-cancel). Template `create-release.yml` / `update.yml` left as-is (manual/toolchain
  triggers only).
- Next: Phase 5 — presented function-space options A (faithful AC²_δ), B (parametrized mild-solution,
  recommended), C (one-direction only); open. Prereqs: semigroups 1.8/2.7.

## 2026-12-24 — Phase 5 start: semigroup lemmas 1.8 (RL) and 2.7 (Hadamard) [helpers]
- We finalized **Option B** (parametrized mild-solution class), with: non-vacuity as a MAIN target
  (Phase-3 fixed point lies in the class under H1, + smoothness only if genuinely needed), and the
  direction order "fixed point ⇒ BVP solution" first, then the converse (fallback = Option C).
  Timebox ≈3 weeks. MAIN items pending: `ᴴD^{α,β}` def, solution-class def,
  both Lemma 3.1 directions.
- DONE `rlInt_semigroup` (Lemma 1.8), `HadamardFc/RLSemigroup.lean`, axiom-clean. The hard part was
  the Fubini swap over the triangle `a≤r≤s≤t` (Mathlib has no triangular interval-Fubini):
  * `sgKer t α β f s r` = `(t-s)^(α-1)(s-r)^(β-1) f r` on `r≤s`, else 0.
  * `sgKer_integrable` (prod-integrability over `Ioc a t × Ioc a t`) via `integrable_prod_iff`
    (AEStronglyMeasurable of the indicator of `{p|p.2≤p.1}` of a product-measurable base, using
    `Measurable.pow_const` for `rpow`, `AEStronglyMeasurable.comp_snd` for `f∘snd`; slice
    integrability from `rlIntegrand_intervalIntegrable`; the slice-norm integral dominated by
    `M(t-a)^β/β·(t-s)^(α-1)`).
  * `rlInt_swap` via `integral_integral_swap`, converting interval↔restricted-measure integrals with
    `integral_of_le`, `Measure.restrict_restrict_of_subset`, `setIntegral_congr_ae`; inner integrals
    computed as `Ioc a s`- / `Icc r t`-indicators.
  * `kernel_s_integral` (inner `s`-integral closed form) derived directly from `rlInt_rpow`.
  * Final assembly: Γ-factor algebra + an a.e.-in-`r` application of `kernel_s_integral` (excluding
    the null point `r=t`, where the identity can fail when `α+β=1`).
- DONE `hadInt_semigroup` (Lemma 2.7), `HadamardFc/HadSemigroup.lean`, axiom-clean: transfer of 1.8
  via `hadInt_eq_rlInt` (KEY STRATEGY — the RL singular-kernel work is reused, not repeated).
  Subtlety: unfold only the OUTER `rlInt` via `show` (not `unfold rlInt`, which also unfolds the
  inner one and blocks the `rw`).
- `lake build` green; both theorems `#print axioms` = [propext, Classical.choice, Quot.sound].
- Next: record the MAIN Lean statements (ᴴD^{α,β} def, solution-class def, both Lemma 3.1
  directions) first; then the inversion 5.2.

## 2026-12-24 — Phase 5 MAIN definitions + Lemma 3.1 design
- Presented MAIN items; finalized the definitions and both Lemma 3.1 directions, and chose the
  **concrete C² form** for the `⟹`-regularity hypothesis.
- DONE (definitions, `HadamardFc/HHDeriv.lean`, build-clean): `eulerδ` (= t·deriv), `hhD2`/`hhD1`
  (ᴴD^{α,β} / ᴴD^{α-1,β}, n=2/1; share the Hadamard orders since 1-(α-1)=2-α), `seqD` (sequential
  operator of (1.1)), `BVPData.SolvesBVP` (system (3.1) + BC (1.2)).
- Key realization: the paper's Lemma 3.1 RHS (3.2)/(3.3) IS the codebase's `Φ₁`/`Φ₂`, so Lemma 3.1 is
  `SolvesBVP ⟺ (u=Φ₁ u v h₁ h₂ ∧ v=Φ₂ …)`. Statements `lemma31_mpr` (⟸, to do first), non-vacuity,
  `lemma31_mp` (⟹) recorded in BLUEPRINT (finalized, not yet proved — kept out of the build until
  proven, no WIP sorries committed).
- Next: 5.2 inversion (`ᴴD^{α,β} ᴴI^α h = h` and `seqD(Φ₁)=h₁`) using the semigroups + FTC
  (`δ²ᴴI²=id`) + annihilation of `(log t)^{γ-1}`; then `lemma31_mpr` (⟸) and non-vacuity.

## Phase 5.2a — δ-calculus atoms (HadDeriv.lean)

- Re-extracted `aims2024.pdf` (pure-stdlib zlib/text-operator script; no PDF tooling installed) and
  read the **full proof of Lemma 3.1** (pp. 25856–25859). Confirmed `Φ₁/Φ₂` match eqs (3.2)/(3.3)
  **verbatim**: `u = c₀(log t)^{γ₁-1} − k₁ᴴI¹u + ᴴI^{α₁}h₁` with `c₀=(X₁+A·X₂)/Δ` from the BC linear
  system `c₀−A·d₀=X₁`, `d₀−B·c₀=X₂`.
- **Correction** to an earlier (wrong) blueprint note: `seqD` does NOT annihilate `(log t)^{γ-1}`.
  `hhD2[(log t)^{γ-1}]=0` but `hhD1[(log t)^{γ-1}]=Γ(γ)(log t)^κ/Γ(κ+1)≠0` (κ=β(2-α)); the paper's
  `−k·ᴴI¹u` term is what compensates (eq. 3.9). Blueprint 5.2 updated.
- Scope finding: the ⟸ ("direct computation") needs Thm 2.5/2.6-level Hadamard fractional-calculus
  identities absent from Mathlib — to be built bottom-up as helper lemmas.
- New file `HadamardFc/HadDeriv.lean`, wired into `HadamardFc.lean`:
  * `eulerδ_log_rpow` — `δ(log t)^p = p(log t)^{p-1}` for t>1 (via `Real.hasDerivAt_log` +
    `HasDerivAt.rpow_const`).
  * `eulerδ_hadInt_one` — `δ(ᴴI¹g)=g` (FTC `integral_hasDerivAt_right`; caller supplies
    integrability/measurability/continuity, so it applies at interior points).
  * (power-integral atom `hadInt_rpow_log` already existed in HadBasic.)
- `lake build` EXIT 0 (7420 jobs). `#print axioms` for both new lemmas: only
  `[propext, Classical.choice, Quot.sound]`.
- Note: `hreg` is on `ᴴI^{2-γ}u` (= `hadInt ((2-α)(1-β)) u`), NOT on `u`, so the class
  admits the genuine `(log t)^{γ-1}` solutions; non-vacuity needs f,g∈C¹ (composite C¹).

## Phase 5 — solution-class regularity fix (we-directed)

We caught a sharp-regularity error: C² on the *closed* interval empties the class. For 0<β, α<2,
κ=β(2-α)∈(0,1); the forcing part of ᴴI^{2-γ}u is ᴴI^{2-κ}h with constant piece c(log t)^{2-κ}/Γ(3-κ)
(c=f(1,0,0)≠0), whose δ² = c(log t)^{-κ}/Γ(1-κ) blows up at t=1. So real solutions have
ᴴI^{2-γ}u ∈ C¹[1,e] but only C²(Ioc 1 e) — matches paper's AC²_δ.

Changes (HHDeriv.lean; defs recompile, full `lake build` EXIT 0, 7439 jobs):
- `SolvesBVP`: differential equations now on `Set.Ioo 1 (exp 1)` (was Icc); BCs stay at 1 and e.
  Keeps eulerδ's two-sided `deriv` off both endpoints.
- New `HilferReg α β u` := `ContDiffOn ℝ 1 (ᴴI^{(2-α)(1-β)}u) (Icc 1 e) ∧ ContDiffOn ℝ 2 … (Ioc 1 e)`.
  This is the `⟹`-direction hypothesis (hreg = HilferReg α₁ β₁ u ∧ HilferReg α₂ β₂ v).
- Non-vacuity hypothesis recorded as **f,g jointly C¹**, NOT the composite t↦f(t,u,v) (only AC,
  since u′∼(log t)^{γ-2}); joint-C¹ + AC gives ᴴI^{1-κ}h ∈ C¹(Ioc 1 e).
- Inversion ᴴD^{α,β}ᴴI^α h = h to be stated on `Ioo 1 e`.

## Phase 5.2 — inversion ingredients (b),(c) (HadInversion.lean)

Decomposed the RL fractional FTC `I^κ(D I^{1-κ}G)=G` (G=h∘exp∈C¹, κ=β(2-α)∈(0,1)) via the Caputo
split, to avoid singular-kernel integration-by-parts:
  I^κ(D I^{1-κ}G) = I^κ I^{1-κ}G' + G(0)·I^κ[σ^{-κ}]/Γ(1-κ) = (G-G(0)) + G(0) = G.

New file HadamardFc/HadInversion.lean (wired into HadamardFc.lean; lake build EXIT 0, 7441 jobs;
both lemmas axiom-clean [propext, Classical.choice, Quot.sound]):
- rlInt_rpow_neg  — (b) I^κ[σ^{-κ}] = Γ(1-κ). From rlInt_rpow with β=1-κ (output exponent 0).
- rlInt_caputo    — (c) I^κ I^{1-κ}G' = G - G(0). rlInt_semigroup (κ+(1-κ)=1) + rlInt_one +
                    intervalIntegral.integral_deriv_eq_sub.

Remaining crux (a): D(I^{1-κ}G) = I^{1-κ}G' + G(0)σ^{-κ}/Γ(1-κ) — differentiating a fractional
integral (moving-boundary Leibniz with singular kernel x^{-κ}). Mathlib has fixed-interval
parametric differentiation (hasDerivAt_integral_of_dominated_loc_of_deriv_le) but not the
moving-boundary+singular-kernel case. This is the next target; then assemble the RL inversion,
transfer to Hadamard (δ↔d/dσ under s=exp σ), and conclude hhD2(ᴴI^α h)=h on Ioo 1 e.

## Phase 5.2 — de-risk: RL inversion capstone (HadInversion.lean)

Per we "de-risk first": built the RL fractional FTC `I^κ(D I^{1-κ}G)=G` taking ingredient (a) and
the Caputo value (c) as hypotheses, so the composition (a)+(b)+(c)→G is validated before proving (a).
We also flagged (correctly) that under f,g∈C¹ the forcing h is only AC (h'∼(log t)^{γ-2} singular
at t=1, via u'), so G=h∘exp is AC with G' integrable — the chain must ultimately be stated for AC G,
which needs an integrable-function semigroup (current rlInt_semigroup assumes continuity; upgrade
pending).

New (all axiom-clean; lake build EXIT 0, 7441 jobs):
- rlInt_congr_Ioo   — rlInt depends on integrand only on Ioo a t (singular-kernel-safe congruence).
- rlInt_add_of_int  — additivity from kernel integrability (singular-kernel analogue of rlInt_add).
- rlInt_frac_inv    — I^κ(D I^{1-κ}G)=G, given (a) `ha`, (c) `hcap`, and 2 integrability
                      side-conditions; uses (b) rlInt_rpow_neg internally. Capstone validated.

Next: prove (a) via our route (FTC-2 G=G(0)+I¹G'; apply I^{1-κ}; power rule gives
G(0)σ^{1-κ}/Γ(2-κ); I^{2-κ}G'=I¹(I^{1-κ}G'); differentiate via FTC-right; (1-κ)/Γ(2-κ)=1/Γ(1-κ)).
Then discharge (a) + the integrability side-conditions, transfer to Hadamard, assemble ⟸.

## Phase 5.2 — integrable-function semigroup (RLSemigroupInt.lean)

We-chosen path (integrable semigroup → AC (a)). Built the L¹ semigroup at the instance the
inversion needs — inner order 1, I^α(I¹f)=I^{α+1}f — where the inner kernel (s-r)^{1-1}=1 is
non-singular, so the triangular kernel is the separable product (t-s)^{α-1}·f(r) on {r≤s} and
product-integrability is an L¹⊗L¹ fact (Integrable.mul_prod) + indicator.

New file HadamardFc/RLSemigroupInt.lean (wired in; lake build EXIT 0, 7443 jobs; all axiom-clean):
- rlInt_swap_of_integrable : Fubini swap taking product-integrability as a hypothesis (the swap's
  inner-integral steps use no continuity; serves both continuous and integrable cases).
- sgKer_one_integrable     : β=1 kernel integrability for interval-integrable f (mul_prod+indicator).
- rlInt_one_semigroup_int  : I^α(I¹f)=I^{α+1}f for f interval-integrable, α>0.

Next: (a) for AC G via the route: G=G(0)+I¹G' (FTC-2); I^{1-κ}G = G(0)σ^{1-κ}/Γ(2-κ)+I^{2-κ}G'
(rlInt_add + rlInt_rpow + rlInt_one_semigroup_int now available); D(I^{2-κ}G')=I^{1-κ}G' (non-singular
Leibniz, kernel (σ-x)^{1-κ}); combine using (1-κ)/Γ(2-κ)=1/Γ(1-κ). Then discharge (a) into
rlInt_frac_inv, transfer to Hadamard, assemble ⟸.

## Phase 5.2 — ingredient (a), steps 1–2: integrated Caputo decomposition

rlInt_sub_split (HadInversion.lean, axiom-clean, build EXIT 0): for G AC on [0,ρ] (deriv G integrable,
HasDerivAt on interior), ρ>0:
  I^{1-κ}G ρ = G(0)·ρ^{1-κ}/Γ(2-κ) + I^{2-κ}(deriv G) ρ.
Proof: FTC-2 (integral_eq_sub_of_hasDeriv_right_of_le, right-derivative form, handles G' singular at 0)
gives G = G(0)+I¹G'; rlInt_congr_Ioo substitutes; rlInt_add splits (primitive continuous = G-G0 via
hFTC+congr); rlInt_rpow for the constant term; rlInt_one_semigroup_int collapses I^{1-κ}(I¹G')=I^{2-κ}G'.

Remaining for (a): differentiate the RHS at σ — D[G(0)ρ^{1-κ}/Γ(2-κ)]=G(0)σ^{-κ}/Γ(1-κ) (rpow deriv +
(1-κ)/Γ(2-κ)=1/Γ(1-κ)) and D[I^{2-κ}(deriv G)]=I^{1-κ}(deriv G) (step 3: either inner-(1-κ) integrable
semigroup via integrable_prod_iff' [integrate s first: singular (s-r)^{-κ} integrates to finite
(t-r)^{1-κ} since outer order gives α+β=2-κ>1], then ordinary FTC-right; or non-singular Leibniz).
Then HasDerivAt.congr_of_eventuallyEq on Ioo 0 T gives (a), discharging rlInt_frac_inv.

## Phase 5.2 — (a) final-step plan (hypothesis decision recorded)

Decision: ingredient (a) will carry `ContinuousOn (deriv G) (Set.Ioc 0 T)` (G' continuous except
possibly at the singular endpoint 0) + integrability. Satisfied in-application (h=f(·,u,v), f,g∈C¹:
G'∼σ^{γ-2} singular only at 0). Enables the ordinary-FTC route for term 2.

Remaining sub-tasks to finish (a) (then it discharges rlInt_frac_inv):
1. Inner-(1-κ) semigroup  rlInt 0 1 (rlInt 0 (1-κ) f) t = rlInt 0 (2-κ) f t  (f integrable):
   via rlInt_swap_of_integrable + a new sgKer integrability for OUTER order 1 (kernel
   (p.1-p.2)^{-κ}f(p.2), outer (t-s)^0=1) using integrable_prod_iff' — integrate s first so the
   singular (s-r)^{-κ} integrates to finite (t-r)^{1-κ}; assembly mirrors rlInt_semigroup with
   α=1,β=1-κ (e2 via kernel_s_integral). Helper: leftKernel_intervalIntegrable (s-r)^{β-1} via
   intervalIntegrable_rpow'.comp_sub_right.
2. Continuity of w = rlInt 0 (1-κ) (deriv G) at σ∈(0,T), from deriv G continuous on Ioc 0 T
   (split the fractional integral: r=0 singularity contributes a smooth-in-ρ term, rest is
   rlInt of a continuous function via rlInt_continuousOn).
3. term 2 HasDerivAt: rlInt 0 (2-κ) f = I¹ w (semigroup step 1) then integral_hasDerivAt_right.
4. term 1 HasDerivAt: HasDerivAt.rpow_const + (1-κ)/Γ(2-κ)=1/Γ(1-κ) (Gamma recurrence).
5. Assemble (a) via HasDerivAt.congr_of_eventuallyEq on Ioo 0 T using rlInt_sub_split; then
   discharge rlInt_frac_inv; transfer to Hadamard (δ↔d/dσ); assemble lemma31_mpr.

## Phase 5.2 — (a) sub-task 1 DONE: complementary outer-order-1 integrable semigroup

`rlInt_one_semigroup_int'` : I¹(I^β f) = I^{1+β} f for 0<β, a≤t, f IntervalIntegrable (RLSemigroupInt).
Gives the needed I¹(I^{1-κ}G') = I^{2-κ}G'. Axiom-clean; full `lake build` EXIT 0 (7443 jobs).

Key: outer order 1 ⇒ outer kernel (t-s)^0=1 non-singular, inner (s-r)^{β-1} singular ⇒ kernel is
NOT a separable product (it is (s-r)^{β-1}·f(r)), so Integrable.mul_prod fails. Used
integrable_prod_iff' (integrate s first): for fixed r the singular inner kernel integrates to the
finite (t-r)^β/β, dominated by (t-a)^β/β·|f(r)| with f integrable. Measurability witness for the
norm-integral-in-r obtained via hmeas.norm.prod_swap.integral_prod_right'. New helpers:
  - leftKernel_intervalIntegrable : (s-r)^{β-1} IntervalIntegrable on [r,t] (intervalIntegrable_rpow'.comp_sub_right)
  - integral_leftKernel : ∫_r^t (s-r)^{β-1} = (t-r)^β/β (integral_comp_sub_right + integral_rpow)
  - sgKer_outerOne_integrable : product-integrability of the α=1 kernel for integrable f
Assembly mirrors rlInt_semigroup with α:=1 (e1, swap via rlInt_swap_of_integrable, e2 via kernel_s_integral).

## Phase 5.2 — ingredient (a) C¹ version DONE (decision: C¹ forcing for lemma31_mpr)

Decision (AskUserQuestion): (1) prove the C¹ (a) now, defer the general singular-G' (a) to ⟹;
(2) state lemma31_mpr with h₁,h₂ ∈ C¹ (jointly). Rationale surfaced while tracing (a)→lemma31_mpr:
  - The pointwise ODE seqD(Φ₁)=h₁ on Ioo 1 e expands to δ(ᴴI^{1-κ}h₁)=D^κ h₁; for merely-continuous
    h₁ that classical derivative need not exist pointwise ⇒ Mathlib deriv=junk ⇒ equation false.
    C¹ forcing makes it true.
  - With h₁∈C¹, G=h₁∘exp∈C¹ and G'(τ)=h₁'(e^τ)e^τ is continuous up to τ=0 (NO singularity), so the
    singular-G' generality of (a) is never exercised by lemma31_mpr (it is a ⟹-direction need).

rlInt_hasDerivAt_caputo (HadInversion, axiom-clean): hκ1, hGcont:ContinuousOn G (Icc 0 T),
hGderiv:∀σ∈Ioo 0 T, HasDerivAt G (G' σ) σ, hG'cont:ContinuousOn G' (Icc 0 T) [CLOSED] ⊢
∀σ∈Ioo 0 T, HasDerivAt (rlInt 0 (1-κ) G) (rlInt 0 (1-κ) G' σ + G0·σ^{-κ}/Γ(1-κ)) σ.
Proof: rlInt_sub_split (I^{1-κ}G = G0·ρ^{1-κ}/Γ(2-κ) + I^{2-κ}G' on Ioo 0 T; deriv G↔G' via congr_ae
/rlInt_congr_Ioo) ; power term via Real.hasDerivAt_rpow_const with (1-κ)/Γ(2-κ)=1/Γ(1-κ)
(Gamma_add_one) ; I^{2-κ}G' term: =I¹w (rlInt_one_semigroup_int', w=I^{1-κ}G' cont via
rlInt_continuousOn) then integral_hasDerivAt_right (w interval-integrable + ContinuousAt + SMAF).
Assembled with HasDerivAt.add + congr_of_eventuallyEq on Ioo 0 T.

Full lake build EXIT 0 (7443 jobs). NEXT: lemma31_mpr (MAIN, C¹ forcing) — record the statement first.

## Phase 5.2 — lemma31_mpr SETTLED (C¹ forcing); build started

lemma31_mpr statement finalized by we: (P:BVPData)(hΔ:Δ≠0){u v h₁ h₂}
(hh₁ hh₂ : ContDiffOn ℝ 1 h_i (Icc 1 e)) (hu hv : ∀ t∈Icc 1 e, u t = Φ₁.. / v t = Φ₂..) ⊢
SolvesBVP h₁ h₂ u v. Fixed-point eqn on CLOSED [1,e] (gives BCs free: γ₁>1 ⇒ (log 1)^{γ₁-1}=0).

Proof plan (seqD = ᴴI^κ (δ²+kδ) ᴴI^{2-γ}, factored): needs two RL derivative atoms that transfer to
Hadamard via hadInt_eq_rlInt' + eulerδ↔d/dτ (t=exp τ):
  (I)  δ I^{2-κ}h = I^{1-κ}h         [= rlInt_hasDerivAt_succ with ν=1-κ]
  (II) I^κ(δ I^{1-κ}G)=G             [capstone rlInt_frac_inv, discharged by C¹ (a)+(c)]
plus δ-atoms for (log t)^{γ-1} & ᴴI¹u terms, and the X₁/X₂ boundary algebra.

DONE helper: rlInt_hasDerivAt_succ (HadInversion, axiom-clean): φ cont on [0,T], ν>0 ⇒
∀σ∈Ioo 0 T, HasDerivAt (rlInt 0 (ν+1) φ) (rlInt 0 ν φ σ) σ. Proof: I^{ν+1}φ=I¹(I^νφ)=∫₀^·(I^νφ)
(rlInt_one_semigroup_int'), I^νφ continuous (rlInt_continuousOn), FTC-right. Clean Leibniz (no
boundary term). Subsumes the FTC step inside (a). lake build EXIT 0.

DONE helper: eulerδ_comp_exp (HadDeriv, axiom-clean): F DifferentiableAt (e^τ) ⇒
eulerδ F (e^τ) = deriv (fun s => F (e^s)) τ. The δ↔d/dτ bridge (chain rule through exp) that turns
Hadamard-derivative identities into RL ones (with hadInt_eq_rlInt'). lake build EXIT 0.

## Phase 5.2 — step 1 DONE: closed RL fractional FTC (C¹) rlInt_frac_inv_C1

rlInt_frac_inv_C1 (HadInversion, axiom-clean): G∈C¹ (hGcont on Icc 0 T, hGderiv on Ioo 0 T with
explicit G', hG'cont on Icc 0 T), τ∈Ioo 0 T ⊢ rlInt 0 κ (fun σ => deriv (rlInt 0 (1-κ) G) σ) τ = G τ.
Proof (NO dangling hyps; bypasses rlInt_caputo's closed-deriv-G requirement):
  - (a) rlInt_hasDerivAt_caputo rewrites deriv(I^{1-κ}G)=I^{1-κ}G'+G0σ^{-κ}/Γ(1-κ) on Ioo (rlInt_congr_Ioo)
  - split via rlInt_add_of_int with:
      hint_w = (τ-·)^{κ-1}·w integrable (w=I^{1-κ}G' cont, rlKernel×continuousOn)
      hint_p = (τ-·)^{κ-1}·(c·σ^{-κ}) integrable via new betaKernel_intervalIntegrable
  - piece 1 (c'): I^κ(I^{1-κ}G')=I¹G'=∫₀^τ G'=Gτ-G0 (rlInt_semigroup + FTC-2
      integral_eq_sub_of_hasDeriv_right_of_le, G' cont on [0,τ] from hG'cont — interior deriv only)
  - piece 2 (b): I^κ(c·σ^{-κ})=c·Γ(1-κ)=G0 (rlInt_const_mul+rlInt_rpow_neg+div_mul_cancel₀)
  - (Gτ-G0)+G0=Gτ.
New helper betaKernel_intervalIntegrable: (τ-σ)^{κ-1}·σ^{-κ} interval-integrable on [0,τ] (0<κ<1),
split at τ/2 (each half: one singular rpow × one continuous), via continuousOn_mul/mul_continuousOn+trans.
Both axiom-clean; lake build EXIT 0. NEXT: step 2 — Hadamard inversion hhD2 α β (ᴴI^α h)=h on Ioo 1 e.

## Phase 5.2 — step 2 DONE: full Hadamard inversion hhD2_hadInt_eq (axiom-clean)

eulerδ_hadInt_succ (2b, HadInversion, axiom-clean): ν>0, h cont [1,e] ⊢
∀ t∈Ioo 1 e, δ(ᴴI^{ν+1}h) t = ᴴI^ν h t. (rlInt_hasDerivAt_succ + eulerδ_hadInt_comp_exp bridge
+ ← hadInt_eq_rlInt; t=exp(log t).)

contDiffOn_one_comp_exp (C¹-transfer, HadInversion, axiom-clean): h∈ContDiffOn ℝ 1 [1,e] ⊢
G=h∘exp is (1) cont on Icc 0 1, (2) HasDerivAt (derivWithin h [1,e] (e^σ)·e^σ) on Ioo 0 1
[chain rule: DifferentiableWithinAt.differentiableAt at interior via Icc_mem_nhds +
derivWithin_of_mem_nhds; comp Real.hasDerivAt_exp], (3) G' cont on **closed** Icc 0 1
[ContDiffOn.continuousOn_derivWithin with uniqueDiffOn_Icc, ∘ exp]. Uses derivWithin (NOT deriv)
so the endpoint σ=0 (e^0=1, boundary) is covered — matches rlInt_frac_inv_C1's explicit-G' interface.

hadInt_eulerδ_inv (2c capstone, HadInversion, axiom-clean): 0<κ<1, h∈C¹[1,e] ⊢
∀ t∈Ioo 1 e, ᴴI^κ(δ ᴴI^{1-κ}h) t = h t. Transfer of rlInt_frac_inv_C1 via hadInt_eq_rlInt +
rlInt_congr_Ioo (pointwise δ(ᴴI^{1-κ}h)(e^σ)=deriv(I^{1-κ}G)σ from eulerδ_hadInt_comp_exp +
rlInt_hasDerivAt_caputo) + contDiffOn_one_comp_exp.

eulerδ_congr_Ioo (glue, HadInversion, axiom-clean): f=g on Ioo 1 e ⊢ δf=δg on Ioo 1 e
(Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds) + EventuallyEq.deriv_eq).

hhD2_hadInt_eq (**INVERSION, axiom-clean**): α>0, 0<(2-α)(1-β), 0<β(2-α)<1, h∈C¹[1,e] ⊢
∀ t∈Ioo 1 e, ᴴD^{α,β}(ᴴI^α h) t = h t. Assembly:
  step1  ᴴI^{2-γ}(ᴴI^α h)=ᴴI^{2-κ}h       (hadInt_semigroup, order via ring: (2-α)(1-β)+α=(1-κ)+1)
  hStar  δ(ᴴI^{2-γ}(ᴴI^α h))=ᴴI^{1-κ}h    (eulerδ_congr_Ioo step1 + eulerδ_hadInt_succ)
  hStar2 δ²(…)=δ(ᴴI^{1-κ}h)               (eulerδ_congr_Ioo hStar)
  then   ᴴI^κ δ²(…)=ᴴI^κ δ(ᴴI^{1-κ}h)=h   (hadInt_congr_Ioo on Ioo 1 t + hadInt_eulerδ_inv)
Edge cases excluded by hyps: α=2 (κ=0), β=0 (κ=0), β=1 (2-γ=0) — MUST flag before finalizing
lemma31_mpr (whose finalized statement has no κ hyps; BVPData allows α=2, β∈{0,1}).
Full lake build EXIT 0 (7443 jobs). NEXT: lemma31_mpr (δ-atoms for (log t)^{γ-1} & ᴴI¹u terms,
boundary algebra Φ₁(1)=0 / Φ₁(e)=Σλᵢ I^{δᵢ}v(θᵢ), assemble SolvesBVP).

## Phase 5.2 — lemma31_mpr prep: sequential-derivative atoms A1-A5 (HadSeqAtoms.lean, axiom-clean)

Reconstructed the ⟸ "direct computation" (paper leaves it implicit, p.25859). Mechanism via the
factored operator seqD = ᴴI^κ δ(δ+k) ᴴI^{2-γ}:
  seqD(Φ₁) = h + kᴴI¹h + c₀kΓ(γ)L^κ/Γ(κ+1) - k·ᴴD^{α-1,β}u - k²ᴴI^{2-α}u          (★)
  substitute u=Φ₁: ᴴD^{α-1,β}u = c₀Γ(γ)L^κ/Γ(κ+1) - kᴴI^{2-α}u + ᴴI¹h              (★★)
  (★)+(★★) ⟹ seqD(Φ₁)=h exactly (all residual terms cancel).

Paper identities used (Def 2.4 n=2, Thm 2.5/2.6 Kilbas): γ=α+2β-αβ, κ=β(2-α), 2-γ=(2-α)(1-β),
κ+2-γ=2-α, (2-γ)+γ=2 (so Γ(2)=1 kills the inner power).

Atoms (all on Ioo 1 e, all #print axioms = [propext, Classical.choice, Quot.sound]):
  A1 hhD1_hadInt_eq    : ᴴD^{α-1,β}(ᴴI^α h) = ᴴI¹ h           (h cont [1,e])
  A2 hhD2_hadIntOne_eq : ᴴD^{α,β}(ᴴI¹ f)   = ᴴD^{α-1,β} f     (f cont)
  A3 hhD1_hadIntOne_eq : ᴴD^{α-1,β}(ᴴI¹ f) = ᴴI^{2-α} f       (κ+2-γ=2-α by ring)
  A4 hhD2_logRpow_eq   : ᴴD^{α,β}[(log t)^{γ-1}]   = 0         (δ² kills the linear Γγ·log)
  A5 hhD1_logRpow_eq   : ᴴD^{α-1,β}[(log t)^{γ-1}] = Γγ/Γ(κ+1)·(log t)^κ
  (+ private hadInt_2γ_logRpow: ᴴI^{2-γ}[(log s)^{γ-1}]=Γγ·log t)
All proved by the same recipe as hhD2_hadInt_eq: semigroup collapse + eulerδ_hadInt_succ +
eulerδ_congr_Ioo + hadInt_congr_Ioo (+ hadInt_rpow_log for the power terms). Full lake build EXIT 0
(7445 jobs). NEXT: assemble lemma31_mpr (ODE via (★)/(★★) + linearity-through-ᴴI^{2-γ}; boundary
algebra X₁/X₂/Δ). PROPOSED STATEMENT shown to us (adds per-component nondegeneracy hyps
0<β_i(2-α_i), 0<(2-α_i)(1-β_i) excluding degenerate κ_i=0 / 2-γ_i=0 corners) — open.

================================================================================
Phase 5.3a COMPLETE — lemma31_mpr (Lemma 3.1 converse ⟸) fully closed, axiom-clean.
================================================================================

lemma31_mpr (HadamardFc/HadReg.lean, in namespace BVPData): for Δ≠0, h₁,h₂∈C¹[1,e], the
per-component non-degeneracy 0<β_i(2-α_i) and 0<(2-α_i)(1-β_i), and u,v continuous with
u=Φ₁(u,v,h₁,h₂), v=Φ₂(…) pointwise on [1,e] ⟹
    SolvesBVP h₁ h₂ u v  ∧  HilferReg α₁ β₁ u  ∧  HilferReg α₂ β₂ v.
#print axioms = [propext, Classical.choice, Quot.sound]. Full lake build EXIT 0 (7449 jobs).

Design (differs from the original (★)/(★★) atom plan above — superseded):

1. GENERIC SHAPE LAYER (HadLemma31.lean). The ODE seqD w = h depends only on the *shape*
   w = c·(log)^{γ-1} - k·ᴴI¹w + ᴴI^α h on Ioo 1 e (γ=α+2β-αβ). The boundary constant c is
   immaterial (δ² kills the log term), so ONE proof serves both components:
     hadInt_p_logform              : ᴴI^{2-γ}(shape) = c·Γγ·log - k·ᴴI^{p+1}w + ᴴI^{p+α}h  (K1)
     eulerδ_hadInt_p_logform       : δ(ᴴI^{2-γ}w) = c·Γγ - k·ᴴI^{2-γ}w + ᴴI^{1-κ}h          (D1)
     eulerδ_eulerδ_hadInt_p_logform: δ²(ᴴI^{2-γ}w) = -k·δ(ᴴI^{2-γ}w) + δ(ᴴI^{1-κ}h)          (D2)
     seqD_eq_of_logform            : seqD w = h   (ONE hadInt_add_of_int split: continuous
                                      -k·δw part vs singular δ(ᴴI^{1-κ}h); hadInt_eulerδ_inv;
                                      the ±k·ᴴI^κ(δw) terms cancel).
   seqD_Φ₁_eq / seqD_Φ₂_eq are one-line instances (c=(X₁+A·X₂)/Δ, γ₁; c=(X₂+B·X₁)/Δ, γ₂).
   Supporting HasDerivAt atoms: hadInt_succ_hasDerivAt, hadInt_order_hasDerivAt (μ-form),
   hadInt_oneSubκ_hasDerivAt, eulerδ_hadInt_oneSubκ_value, eulerδ_hadInt_oneSubκ_kernel_integrable.

2. BOUNDARY (OpValidation.lean). boundary_of_phi (factored core of fixedPoint_boundary 3.9) gives
   u 1 = 0, u e = Σ λ_i ᴴ... , v 1 = 0, v e = Σ μ_j ... directly from u=Φ₁, v=Φ₂.

3. REGULARITY (HadReg.lean). Endpoint-aware C¹/C² layer, since our Hadamard HasDerivAt atoms live
   on the OPEN Ioo 1 e:
     contDiffOn_one_Icc_of_hasDerivAt  (C¹ on [1,e], both endpoints via Ici/Iic_of_tendsto_deriv)
     contDiffOn_one_Ioc_of_hasDerivAt  (C¹ on (1,e], right endpoint only)
     contDiffOn_two_Ioc_of_hasDerivAt  (C² on (1,e] from two interior derivatives)
     hadInt_p_logform_hasDerivAt       (HasDerivAt (ᴴI^{2-γ}w) (D1/t) on Ioo)
     oneSubκ_caputoDeriv_continuousOn_Ioc (the Caputo δ(ᴴI^{1-κ}h) is continuous on (1,e] only)
   ⟹ hilferReg_of_logform: ᴴI^{2-γ}w ∈ C¹[1,e] (δw=D1 extends continuously to t=1) and C²(1,e]
   (second derivative blows up at t=1 via the forcing's (log t)^{-κ}; matches the paper's AC²_δ).

Key arithmetic (ring): p+α-1 = 1-κ, p+1-... ; κ=β(2-α)≤2-α<1 derived from 1<α, β≤1.
Mathlib: hasDerivWithinAt_Ici/Iic_of_tendsto_deriv (Calculus/FDeriv/Extend),
contDiffOn_one_iff_derivWithin, contDiffOn_succ_iff_derivWithin, uniqueDiffOn_Icc/Ioc.

NEXT: v0.3 tag; then Phase 5.3b (non-vacuity) and 5.3c (Lemma 3.1 ⟹, lemma31_mp).

================================================================================
## Phase 5.3b (non-vacuity) — AC machinery, step 1: continuity atom (N1)

RLContInt.lean (new, imported in HadamardFc.lean after RLCont): rlInt_continuousAt_Ioo_of_int.
  For β>0, G' continuous on Ioc 0 T (singular at 0) and IntervalIntegrable on [0,T] (L¹),
  rlInt 0 β G' is ContinuousAt every σ₀ ∈ Ioo 0 T.
  Proof (split at δ=σ₀/2 on the open nbhd U=Ioo (3δ/2) T of σ₀):
    rlInt 0 β G' σ = Γ(β)⁻¹·(∫₀^δ (σ-ρ)^{β-1}G'ρ) + rlInt δ β G' σ   (integral_add_adjacent_intervals)
    near part A(σ)=∫₀^δ: bounded kernel (ρ≤δ<σ ⇒ σ-ρ≥δ/2), ContinuousAt via
      continuousAt_of_dominated_interval with dominant K·|G'|, K=(δ/2)^{β-1}+T^{β-1};
    far part rlInt δ β G': ContinuousOn [δ,T] via the existing rlInt_continuousOn (G' cont there).
  This is the N1 crux that the existing rlInt_continuousOn (needs sup|G'|, unit-interval DCT)
  could NOT give for unbounded G'. Axiom-clean [propext, Classical.choice, Quot.sound]. Build EXIT 0.

STILL TODO for 5.3b: (N2) w=I^{1-κ}G' ∈ L¹[0,σ] via integrable_posConvolution (truncated kernel);
then AC rlInt_hasDerivAt_caputo; propagate (eulerδ_hadInt_oneSubκ_*, oneSubκ_caputoDeriv_*,
seqD_eq_of_logform, hilferReg_of_logform, lemma31_mpr) to HadamardAC forcing; then fixedPoint_solvesBVP.

## Phase 5.3b step 2: local integrability atom (N2)

RLContInt.lean: rlInt_intervalIntegrable_of_int.
  For β>0 and G' IntervalIntegrable on [0,T], rlInt 0 β G' is IntervalIntegrable on [0,σ] (σ≤T).
  Proof: Γ(β)·rlInt 0 β G' ρ = ∫₀^ρ (ρ-t)^{β-1}G' t dt is MeasureTheory.posConvolution of
  (Ioo 0 T).indicator G' and (Ioo 0 T).indicator (·)^{β-1}; globally Integrable by
  integrable_posConvolution (kernel (·)^{β-1} integrable on Ioo 0 T since β-1>-1 via
  intervalIntegral.integrableOn_Ioo_rpow_iff). Transfer: W ρ = Γβ·w ρ on Ioc 0 σ (integrands
  agree a.e., endpoints null), so w = Γβ⁻¹W integrableOn Ioc 0 σ ⟹ IntervalIntegrable 0 σ.
  Axiom-clean. Import Mathlib.Analysis.Convolution added to RLContInt.lean.

NEXT: AC rlInt_hasDerivAt_caputo (G' cont on Ioc 0 T + L¹), using N1 (continuity of w) + N2
(w∈L¹) in place of rlInt_continuousOn; then propagate to HadamardAC forcing.

## Phase 5.3b: L¹ fractional semigroup (the hcap piece)

RLSemigroupAC.lean (new): I^κ(I^{1-κ}f) = I¹f for f merely interval-integrable (L¹), 0<κ<1.
  rlInt_semigroup needs CONTINUOUS f (bounds by sup|f|); the AC route's inner f=G' is only L¹.
  Specialized to exponents summing to 1 (exactly what the AC inversion's hcap needs).
  - betaKernel_shift_intervalIntegrable: (t-s)^{κ-1}(s-r)^{-κ} integrable on [r,t]
    (betaKernel_intervalIntegrable shifted by r via IntervalIntegrable.comp_sub_right).
  - sgKer_integrable_oneSum: the triangular kernel sgKer t κ (1-κ) f integrable on the product,
    via integrable_prod_iff' (integrate s first ⟹ inner Beta = (t-r)^{κ+(1-κ)-1}=(t-r)^0=1, so the
    r-integrand is Γκ·Γ(1-κ)·|f r|, integrable since f L¹). Needs ONLY f L¹, no continuity.
  - rlInt_swap_oneSum: Fubini swap, copying rlInt_swap's continuity-free hInnerR/hInnerS +
    integral_integral_swap on sgKer_integrable_oneSum.
  - rlInt_frac_semigroup_oneSum: assemble via e1/e2 (kernel_s_integral) — I^κ(I^{1-κ}f)=I¹f.
  All axiom-clean. Build EXIT 0.

NEXT: AC fractional inversion rlInt_frac_inv_ac (hcap via rlInt_frac_semigroup_oneSum, hint_w via N3),
then hadInt_eulerδ_inv_ac; then AC atoms (hadInt_oneSubκ_hasDerivAt, kernel_integrable) and
HadamardAC predicate; then AC seqD_eq_of_logform / lemma31_mpr; then 5.3b fixedPoint_solvesBVP.

## Phase 5.3b: AC atoms + lemma31_mpr_ac (Lemma 3.1 ⟸ for HadamardAC forcing)

RLContInt.lean: rlInt_continuousOn_Ioc — rlInt 0 β G' continuous on the WHOLE Ioc 0 T (incl.
  top endpoint), for G' cont on Ioc 0 T + L¹. Split like N1 but far part rlInt_continuousOn on the
  closed [δ,T] and transfer via ContinuousWithinAt.mono_of_mem_nhdsWithin (reference set Ioc δ T).
  Needed for the sharp C²(Ioc 1 e) endpoint.
HadInversionAC.lean: HadamardAC predicate (+ of_contDiffOn, comp_exp); rlInt_frac_inv_ac;
  hadInt_eulerδ_inv_ac.
HadLemma31AC.lean: AC analogues of the HadLemma31 atoms — hadInt_oneSubκ_hasDerivAt_ac,
  eulerδ_hadInt_oneSubκ_value_ac, eulerδ_hadInt_oneSubκ_kernel_integrable_ac (N3 for the rlInt part),
  eulerδ_eulerδ_hadInt_p_logform_ac, seqD_eq_of_logform_ac; AC regularity
  oneSubκ_caputoDeriv_continuousOn_Ioc_ac (rlInt_continuousOn_Ioc), hilferReg_of_logform_ac;
  and the BVPData assembly seqD_Φ₁_eq_ac/seqD_Φ₂_eq_ac/lemma31_mpr_ac.
  lemma31_mpr_ac: HadamardAC h₁,h₂ + fixed point of Φ ⟹ SolvesBVP ∧ HilferReg ∧ HilferReg.
All axiom-clean. Build EXIT 0.

NEXT: 5.3b fixedPoint_solvesBVP (Phase-3 fixed point ⟹ h=f(·,u,v) is HadamardAC ⟹ lemma31_mpr_ac);
then the headline existence+uniqueness theorem.

## Phase 5.3b DONE — fixed point solves BVP + headline existence theorem (axiom-clean)

HadShapeC1.lean (C1):
  hadInt_one_hasDerivAt: D(ᴴI¹w)=w/t on Ioo 1 e (HasDerivAt form of the Hadamard FTC).
  shape_hasDerivAt: the Φ-shape w=c(log)^{γ-1}−k·ᴴI¹w+ᴴI^α h has
    D w = (c(γ-1)(log t)^{γ-2} − k w + ᴴI^{α-1}h)/t on Ioo 1 e.
  shape_contDiffOn_Ioc: w ∈ C¹(Ioc 1 e) (deriv continuous away from the singular endpoint 1).
  shape_hadamardAC: the Φ-shape is HadamardAC — clause 3 via congr_uIoo to the explicit L¹ majorant
    Ψ σ = c(γ-1)σ^{γ-2} − k w(e^σ) + ᴴI^{α-1}h(e^σ); σ^{γ-2} integrable since γ>1
    (intervalIntegrable_rpow').

HadForcingAC.lean (C2):
  comp_jointC1_hadamardAC: HadamardAC u, HadamardAC v, f jointly C¹ on [1,e]×ℝ×ℝ ⟹
    f(·,u,v) is HadamardAC. Clauses 1/2 are compositions (continuousOn / ContDiffOn.comp).
    Clause 3: multivariable chain rule deriv(f∘Γ) = fderivWithin F S (Γσ)(e^σ,(U′,V′)) with
    Γσ=(e^σ,(u e^σ,v e^σ)); linearity splits it into e^σ·∂₁f + U′·∂₂f + V′·∂₃f, a sum of
    (bounded continuous)·(L¹) terms (U′,V′ = u,v transferred δ-derivatives, L¹ by HadamardAC);
    matched to the integrand by HasDerivAt.unique + congr_uIoo. Partials' continuity on [0,1] via
    ContDiffOn.continuousOn_fderivWithin + ContinuousOn.clm_apply.

OpSolvesBVP.lean (MAIN, both statements pre-finalized):
  fixedPoint_solvesBVP: Δ≠0, f,g jointly C¹ (+ H1, κ/γ positivity), Fop fixed point p ⟹
    (ext p.fst, ext p.snd) SolvesBVP f(·,u,v) g(·,u,v) ∧ HilferReg both.
    Fop p = p ⇒ u=Φ₁…/v=Φ₂… (DFunLike.congr_fun on the component equality, Fop_fst/snd_apply);
    shape forms ⇒ u,v HadamardAC (shape_hadamardAC, γᵢ>1 from αᵢ>1); forcings HadamardAC
    (comp_jointC1_hadamardAC); discharge lemma31_mpr_ac.
  exists_unique_solution (headline): Δ≠0, H1, H2 (LipOn), jointly C¹, Ξ<1 ⟹ ∃ p, (Fop-fixed-point
    ∧ unique among fixed points) ∧ SolvesBVP ∧ HilferReg both. Combines exists_unique_fixedPoint
    (Phase 3) with fixedPoint_solvesBVP. Docstring notes: uniqueness is among Fop fixed points;
    uniqueness among BVP solutions needs 5.3c (lemma31_mp).

All axiom-clean (propext, Classical.choice, Quot.sound). Full build EXIT 0 (7463 jobs).

NEXT: 5.3c lemma31_mp (Lemma 3.1 ⟹): SolvesBVP ⇒ u=Φ₁ ∧ v=Φ₂ (uniqueness among BVP solutions).

## Phase 5.3c STARTED — forward Hilfer–Hadamard inversion (Lemma 3.1 ⟹) [statement finalized]

Statement finalized (HadamardAC forcing, mp direction only):
  lemma31_mp (hΔ)(hκᵢ hγᵢ)(hh₁ hh₂ : HadamardAC)(hreg₁ hreg₂ : HilferReg)(hsolve : SolvesBVP)
    : (∀ t∈Icc 1 e, u t = Φ₁ u v h₁ h₂ t) ∧ (∀ t∈Icc 1 e, v t = Φ₂ u v h₁ h₂ t).

Proof strategy (w := ᴴI^{2-γ}u, κ := β(2-α), α+κ = γ):
  ᴴI^α(hhD2 u) = ᴴI^γ(δ²w) = ᴴI^{γ-1}(δw) − (δw)(1)·ᴴI^{γ-1}1 = u − (δw)(1)/Γ(γ)·(log)^{γ-1}
  ᴴI^α(hhD1 u) = ᴴI^γ(δw)  = ᴴI^1 u = ᴴI¹u
  ⟹ ᴴI^α h = u − (δw)(1)/Γ(γ)·(log)^{γ-1} + k·ᴴI¹u, i.e. u has the Φ-shape with
  c = (δw)(1)/Γ(γ); u(1)=0 + boundary at e (coupled 2×2, Δ≠0) fix c = (X₁+A X₂)/Δ ⟹ u = Φ₁.
  Subtlety: ᴴI^{γ-1}(δw)=u uses the I^a·δ commutator (boundary term ∝ w(1)=0 vanishes) and the
  semigroup ᴴI^{γ-1}(ᴴI^{2-γ}u)=ᴴI¹u; u's regularity comes from HilferReg (w∈C¹[1,e]∩C²(Ioc)).

HadFwdInv.lean (foundations, axiom-clean):
  hadInt_one_eq: ᴴI^ν 1 (t) = (log t)^ν/Γ(ν+1) for ν>0, t>1 (power rule at exponent 0).
  hadInt_one_eulerδ_sub: ᴴI^1(δ g) t = g t − g 1 on [1,e] (order-1 Hadamard FTC; integrand
    (eulerδ g s)/s = deriv g s for s≠0, then right-derivative FTC integral_eq_sub_of_hasDeriv_right).

TODO 5.3c: ᴴI^α(hhD2 u)/ᴴI^α(hhD1 u) inversion identities (semigroup + the above FTCs +
  I^a·δ commutator), then boundary-constant solving and assembly into lemma31_mp.

### 5.3c next obstacle (identified): general-order L¹ Hadamard semigroup

The inversion identities ᴴI^α(hhD1 u)=ᴴI¹u and ᴴI^α(hhD2 u)=u−c·(log)^{γ-1} reduce (via α+κ=γ,
(γ-1)+1=γ, (γ-1)+(2-γ)=1) to repeated use of ᴴI^a(ᴴI^b f)=ᴴI^{a+b}f. BUT the inner integrand
`eulerδ w = s·(deriv w) s` with w=ᴴI^{2-γ}u is SINGULAR at t=1 (deriv w ∼ (log t)^{p-1}, p=2-γ∈(0,1),
blows up), so the existing `hadInt_semigroup` (needs ContinuousOn f on the CLOSED [1,t]) does not apply.
Need a general-order L¹ semigroup `hadInt a (hadInt b f) = hadInt (a+b) f` for f merely L¹ / singular
at 1 (the a+b=1 case is `rlInt_frac_semigroup_oneSum` in RLSemigroupAC; the general case is new).
Plan: generalize the Fubini+Beta argument of rlInt_frac_semigroup_oneSum to arbitrary a,b>0 (inner
Beta integral gives (t-r)^{a+b-1} with Beta(a,b)=Γa Γb/Γ(a+b), so the a+b=1 collapse to (t-r)^0 no
longer happens — carry the (t-r)^{a+b-1} kernel through), integrability via integrable_prod_iff' with
the product kernel (τ-σ)^{a-1}(σ-ρ)^{b-1} on the simplex. Then the FTC atoms (hadInt_one_eulerδ_sub,
hadInt_one_eq) + hadInt_congr_Ioo + hadInt_self (w(1)=0) assemble the two inversion identities, then
boundary-constant solving ⟹ lemma31_mp. NOTE: lemma31_mp will also need hucont/hvcont hypotheses
(ContinuousOn u,v on [1,e]) — matching the ⟸ direction lemma31_mpr and the paper's C(J) solution
space — which were omitted from the first shown statement; add them.

### 5.3c design decision: add `HadamardAC (δw)` hypothesis to lemma31_mp

Finding: the hhD2 forward inversion ᴴI^α(hhD2 u) = u − (δw)(1)/Γγ·(log)^{γ-1} needs, beyond bare
HilferReg (w=ᴴI^{2-γ}u ∈ C¹[1,e]∩C²(Ioc)): δw=δ(ᴴI^{2-γ}u) continuous at t=1 AND δ²w ∈ L¹ near 1
(δ²w ∼ (log)^{-κ}, κ∈(0,1), L¹ but unbounded). Equivalently: δw is HadamardAC. Bare C²(Ioc) does
not force this (a pathological u with δ²w∼(log)^{-2} satisfies HilferReg), but every genuine solution
/ Φ-shape does. Correctly a disagreement-with-paper STOP point; finalized adding the hypothesis
`HadamardAC (eulerδ (ᴴI^{(2-α)(1-β)} u))` (+ v analogue) to lemma31_mp.

Remaining 5.3c build: (I) AC order-1 FTC ᴴI^1(δG)=G−G(1) for G HadamardAC; (II) ᴴI^{γ-1}(δW)=u
(via ᴴI^1(ᴴI^{γ-1}δW)=ᴴI^γ(δW)=ᴴI¹u + δ, eulerδ_hadInt_one); hhD2 inversion (G=δw plays W's role,
same chain as hhD1 + the (δw)(1)(log)^{κ-1} commutator term via ᴴI^1(δG)=G−G(1)); then assembly:
ᴴI^α(seqD u = h) ⟹ u = c(log)^{γ-1} − k ᴴI¹u + ᴴI^α h with c=(δw)(1)/Γγ, and boundary conditions
(reverse of boundary_of_phi, 2×2 solve, Δ≠0) pin c=(X₁+A X₂)/Δ ⟹ u=Φ₁.

### 5.3c COMPLETE: lemma31_mp (Lemma 3.1 ⟹) — axiom-clean

Files: HadFwdInv.lean (forward inversion atoms, extended), HadLemma31Mp.lean (new, assembly).

Forward inversion atoms (HadFwdInv, all [propext, Classical.choice, Quot.sound]):
- hadInt_one_eulerδ_sub_ac : ᴴI^1(δG)=G−G(1) for G HadamardAC (singular δ-deriv at 1); exp-transfer
  + HadamardAC.comp_exp + σ-space FTC (integral_eq_sub_of_hasDeriv_right_of_le).
- hadInt_γm1_eulerδ_eq : ᴴI^{γ-1}(δW)=u (W=ᴴI^{2-γ}u). From hadInt_α_hhD1_eq giving ᴴI^γ(δW)=ᴴI¹u
  as functions on Ioo, then δ both sides (hadInt_order_hasDerivAt / hadInt_one_hasDerivAt +
  HasDerivAt.congr_of_eventuallyEq + .unique). Needs only u cont + W C¹ + δw cont (hGcont).
- hadInt_α_hhD2_eq : ᴴI^α(hhD2 u)=u−(δw)(1)/Γγ·(log)^{γ-1}. Chain ᴴI^α(ᴴI^κ(δG))=ᴴI^γ(δG)
  =ᴴI^{γ-1}(ᴴI^1(δG))=ᴴI^{γ-1}(G−G(1))=u−(δw)(1)(log)^{γ-1}/Γγ, using the L¹ semigroup
  (RLSemigroupGen), the AC FTC, hadInt_sub/const_mul/one_eq, and hadInt_γm1_eulerδ_eq.
  KEY: the HadamardAC(δw) hypothesis makes G=δw CONTINUOUS on [1,e] (its clause 1), so ᴴI^{γ-1}(δW)
  has a continuous integrand — this removed the earlier singular-integrand obstruction.

Assembly (HadLemma31Mp):
- forward_shape (general α β k): apply ᴴI^α to seqD u = h on Ioo, rearrange hhD2 u = h − k·hhD1 u
  (RHS continuous since δw continuous ⇒ hhD1 u continuous), invert via the two atoms ⇒
  u = (δw)(1)/Γγ·(log)^{γ-1} − k·ᴴI¹u + ᴴI^α h on Ioo. Avoids L¹-additivity over singular hhD2 u.
- lemma31_mp (MAIN statement): shapes for u,v on Ioo (forward_shape) → extend to Icc
  (Set.EqOn.of_subset_closure, closure_Ioo) → read constants at t=e → boundary relations
  cu=X₁+A·cv, cv=X₂+B·cu (per-point rlInt_add/congr/const_mul over the multi-point sums, mirroring
  boundary_of_phi in reverse; A,B defs match) → 2×2 solve cu=(X₁+A·X₂)/Δ (eq_div_iff, Δ=1−AB≠0,
  linear_combination) → u=Φ₁, v=Φ₂ on Icc. Axiom-clean.

Lemma 3.1 now complete in both directions (mpr_ac ⟸ from 5.3b, mp ⟹ now). This upgrades the headline
theorem's uniqueness from "among Fop fixed points" to (with mp) "among all BVP solutions satisfying
the regularity hypotheses". Imported in HadamardFc.lean. Full build pending verification.

## Phase 5.3c reworked (one-sided δ) + 5.3d headline — DONE, axiom-clean

The committed 5.3c `lemma31_mp` was logically valid but **vacuous for genuine solutions**: its
`HadamardAC (eulerδ (ᴴI^{2-γ}u))` hypothesis requires `δw` continuous on the *closed* `[1,e]`, but
`eulerδ` uses the two-sided `deriv` and for a real solution `ᴴI^{2-γ}u ≡ 0` for `t ≤ 1` (since `u(1)=0`
and `u` is `IccExtend`-extended as `0` below `1`), while `∼ c·Γγ·log t` for `t>1` — so the two-sided
derivative at `1` does not exist and `δw` is discontinuous there. We finalized "rework to one-sided δ".

Fix (all axiom-clean [propext, Classical.choice, Quot.sound], full `lake build` EXIT 0, 7464 jobs):

- **HadDeltaReg** (new): `shape_delta_hadamardAC` — for a Φ-shape `w`, `N := c·Γγ − k·ᴴI^{2-γ}w +
  ᴴI^{1-κ}h` is `HadamardAC` (cont [1,e]; C¹ Ioc via `contDiffOn_one_Ioc_of_hasDerivAt`, N'=−k·f'+e₃;
  clause3 `δ²w=δN∈L¹` near 1 = `−k·N(e^σ)+rlInt 0 (1-κ) G'h σ + h1·σ^{-κ}/Γ(1-κ)`, each L¹: N∘exp
  bounded-cont, `rlInt_intervalIntegrable_of_int` for the fractional-integral term, `σ^{-κ}` via
  `intervalIntegral.intervalIntegrable_rpow'` as κ<1). `shape_delta_eq` — `δ(ᴴI^{2-γ}w)=N` on Ioo
  (`eulerδ_hadInt_p_logform` + `(2-α)(1-β)+α-1 = 1-β(2-α)`).
- **DeltaAC** (HadFwdInv): `∃ G, HadamardAC G ∧ ∀t∈Ioo 1 e, δ(ᴴI^{(2-α)(1-β)}u) t = G t`.
- Reworked atoms (HadFwdInv, `maxHeartbeats 800000`): `hadInt_γm1_eulerδ_eq`, `hadInt_α_hhD2_eq`
  now take `(hG:HadamardAC G)(hGeq:δw=G on Ioo)`; swap δw↦G inside the Hadamard integrals by
  `hadInt_congr_Ioo` (nested), and `δ²W=δG` on Ioo via `eulerδ W =ᶠ[𝓝 s] G ⇒ deriv equal`
  (`EventuallyEq.deriv_eq`, equal-on-open-set). Constant becomes `G 1`.
- `forward_shape` (HadLemma31Mp): no longer needs `δw` continuous on closed [1,e]; instead
  `hhD1 u = ᴴI^κ G` on Ioo (congr), `ᴴI^κ G` IS continuous on closed [1,e] (G∈HadamardAC⊂C[1,e]),
  rearrange `hhD2 u = h − k·ᴴI^κ G` (continuous RHS), invert.
- `lemma31_mp` takes `DeltaAC` both; forcings weakened to **continuous** `h₁,h₂` (only `.1` was ever
  used). `SolClass P u v` = `C(J)` + `HilferReg` both + `DeltaAC` both.
- `fixedPoint_solvesBVP` (OpSolvesBVP) extended to also output `DeltaAC` both (via
  `shape_delta_hadamardAC`/`shape_delta_eq` on the fixed-point shape) ⇒ existence ⊆ `SolClass`.
- **Headline `exists_unique_solClass`** (HadUnique, MAIN statement): ∃ `(u,v)∈SolClass`
  solving the nonlinear BVP, unique on `[1,e]` (`EqOn`) among `SolClass` solutions. Uniqueness bridge:
  `lemma31_mp` ⇒ `u'=F₁(u',v')`, `v'=F₂(u',v')` on [1,e] ⇒ bundle `(u',v')` as a `Pair` fixed point of
  `Fop` ⇒ `=p` by `exists_unique_fixedPoint`. Helpers `Φ₁/Φ₂_congr_EqOn`, `F₁/F₂_congr_EqOn`
  (operator depends on args only via [1,e]-values; `hadInt_congr_Ioo`/`rlInt_congr`).

Lemma 3.1 now complete and NON-VACUOUS in both directions over a single honest class `SolClass`, and
the paper's main existence/uniqueness result holds in that class. Tagged v1.0.

## Main.lean (headline index + axiom audits) + OpSolvesBVP/HadUnique refactor

Added `HadamardFc/Main.lean`: `#check` + `#print axioms` for all nine headline theorems
(`exists_unique_solClass`, `exists_unique_solution`, `lemma31_mpr_ac`, `lemma31_mp`,
`fixedPoint_boundary`, `ulamHyers`, `generalizedUlamHyers`, `ulamHyersRassias`,
`generalizedUlamHyersRassias`) — every one reports exactly `[propext, Classical.choice, Quot.sound]`.

**Lake-depth refactor.** Making `OpSolvesBVP` import `HadDeltaReg`+`HadFwdInv` (to output `DeltaAC`)
widened its import closure enough that Lake's *build orchestrator* (not Lean) stack-overflowed when
scheduling any module above it — a Lake tooling limit at this import depth, reproducible only under
`lake build` (raw `lean`/`lake env lean` always succeed). Fixed by reverting those imports:
`fixedPoint_solvesBVP` now *exposes* the two shape equations + the `HadamardAC` forcings in its
conclusion, and `HadUnique` builds `DeltaAC` from them via `shape_delta_hadamardAC`/`shape_delta_eq`.
The default `lake build` (library, oleans) is reliably green. `Main.lean` is verified with
`lake env lean HadamardFc/Main.lean` (a single Lean invocation, no orchestrator) and wired into CI as
such; it is deliberately not imported by the root, since adding its jobs retips the orchestrator.

## Deviation #6 (interior orders) + example audit + CI axiom guard

Recorded **deviation #6** in PAPER_ISSUES.md and README.md: the Phase-5 differential results
(`exists_unique_solClass`, `lemma31_mp`, `lemma31_mpr_ac`) assume strictly interior orders
`0 < βᵢ(2−αᵢ)` and `0 < (2−αᵢ)(1−βᵢ)` (⟺ `1<αᵢ<2`, `0<βᵢ<1`), whereas the paper allows the closed
ranges `βᵢ∈[0,1]`, `αᵢ∈(1,2]`. Cause: at a boundary order `(2−α)(1−β)=0`, and in Lean `hadInt 0 f=0`
(since `Γ(0)⁻¹=0`) — order 0 is the zero map, not the identity — so `ᴴD^{α,β}` would not match the
paper's boundary operator and Lemma 3.1 would fail. Phases 3–4 (integral existence + all stability)
are unaffected. Future work: define order 0 as the identity and extend to `β∈{0,1}`, `α=2`.

**Paper examples re-extracted from `aims2024.pdf` §5** and checked against these hyps:
- Example 5.1 (Thm 3.2): α₁=α₂=3/2, β₁=1/4, β₂=3/4 (γ₁=13/8, γ₂=15/8) — all strictly interior,
  within our hypotheses.
- Example 5.2 (Thm 3.3 + Thm 4.1/4.2): α₁=5/4, β₁=1/2 (interior) but α₂=3/2, **β₂=1** (paper lists
  γ₂=2), so `(2−α₂)(1−β₂)=0` — the v-component is on the excluded boundary. Covered by our
  integral-level results (`exists_unique_fixedPoint`/`exists_unique_solution`, all four stability
  theorems) but NOT by the differential `exists_unique_solClass`.

**CI axiom guard.** The `Main.lean` CI step previously failed only on a non-zero `lean` exit; a bare
`sorry` is only a warning and `#print axioms` just prints, so an axiom regression left exit 0. The
step now tees the output and fails the build if any `depends on axioms` line lists anything beyond
`propext`/`Classical.choice`/`Quot.sound` (catches `sorryAx`), or if fewer than 9 reports appear.
Verified locally: real audit passes; injected `sorryAx`, an injected foreign axiom, and a dropped
report each fail with exit 1. README's CI line updated to state the enforcement.

Commits: `c1ccad9` (deviation #6 docs), `9af1f32` (CI axiom guard). No new Lean proofs — formalization
unchanged and still axiom-clean.
