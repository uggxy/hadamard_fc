# BLUEPRINT.md — proof plan and design decisions

Status legend: `todo` / `wip` / `done`. `[MAIN]` marks a headline result (a core definition or a main theorem).

## Design decisions
- **D1. RL base point is a parameter.** `rlInt (a α : ℝ) (f : ℝ → ℝ) (t : ℝ)`. Phase 1 lemmas are stated for
  general `a` (so `[0,1]` is `a = 0`, and the boundary integrals `I^δ_1` are `a = 1`, for free; Phase 2's
  "RL on [1,θ]" needs no extra work). Alternative: `a = 0` only, then shift by hand.
- **D2. Functions are total `ℝ → ℝ` with `ContinuousOn` hypotheses** (integrals only look at `[a,t]`).
  The space `X = C(Icc 1 e, ℝ)` enters only at Phase 3, via `Set.IccExtend` (continuous on all of ℝ).
- **D3. Hadamard integral is defined as in the paper** (log-kernel, `f s / s`), and the identity
  `hadInt α f (exp τ) = rlInt 0 α (f ∘ exp) τ` is a theorem (substitution `s = exp σ`). All later
  Hadamard properties are corollaries. `e` is written `Real.exp 1`.
- **D4. Pair space.** Mathlib's `X × X` has the max norm; the paper uses `‖u‖+‖v‖`. Choice:
  `Pair := WithLp 1 (X × X)` (norm = `‖u‖+‖v‖`, complete). Banach is applied there. Check API in Mathlib first.
- **D5. Index sets.** `n`, `m` become separate `Fin n`, `Fin m` (paper uses `n` for both sums); data
  `λ : Fin n → ℝ`, `δ : Fin n → ℝ` (δ_i>0), `θ : Fin n → ℝ`, `μ σ η : Fin m → ℝ`. Points `θ_i, η_j` assumed in
  `Icc 1 (exp 1)` (weaker than the paper's `(1,e)`, so our theorems imply the paper's).
  **`k_i` sign is free: use `|k_i|` in all bounds** (paper assumes `k_i>0`; finalized change).
  `L, L̄ ≥ 0` (paper: `>0`) — weaker, implies the paper's.
- **D6. Factored operator.** Let `Φ(u,v,h1,h2) = (Φ1,Φ2)` be eqs. (3.13)–(3.14) with `f(·,u,v), g(·,u,v)`
  replaced by arbitrary continuous `h1,h2`. Then `Φ` is **linear** in `(u,v,h1,h2)`, `F(u,v) = Φ(u,v,f(·,u,v),g(·,u,v))`,
  and: Lipschitz of `F` = linearity + one norm bound for `Φ` + (H2). The same `Φ` handles Phase 4
  (`x = Φ(x,y,f+ν1,g+ν2)`) and Phase 5 (Lemma 3.1 with `h_i`). Avoids repeating the 4-page estimate.
  **The norm bound (3.4) keeps a SEPARATE coefficient per argument** — `|k1|` on `u`, `|k2|` on `v`,
  `(M+W2)/Γ(α1+1)`-type factors on `h1,h2` — never a single collapsed operator norm, so that `Ξ`
  comes out exactly as the paper's (finalized constraint).

## Phase 1 — Riemann–Liouville integral (`HadamardFc/RL*.lean`)
| id | statement | file | status |
|---|---|---|---|
| 1.0 `rlInt` **[MAIN def]** | `rlInt a α f t = (Real.Gamma α)⁻¹ * ∫ s in a..t, (t-s)^(α-1) * f s` | RLDef | done |
| 1.1 kernel+integrand integrable | `rlKernel_intervalIntegrable` (0<α); `rlIntegrand_intervalIntegrable` (0<α, a≤t, ContinuousOn f [a,t]) | RLDef | done |
| 1.2 linearity | `rlInt_add` / `rlInt_sub` (cont. f,g) / `rlInt_const_mul` / `rlInt_neg` | RLLinear | done |
| 1.3 value at base | `rlInt_self : rlInt a α f a = 0` | RLDef | done |
| 1.4 sup bound | `rlInt_abs_le_of_le` : |f|≤C on [a,t] ⇒ |rlInt a α f t| ≤ C(t-a)^α/Γ(α+1) | RLBound | done |
| 1.5 monotone/abs | `rlInt_abs_le` : |rlInt a α f t| ≤ rlInt a α |f| t | RLBound | done |
| 1.6 power rule | `realBetaIntegral` + `rlInt_rpow` (needs a<t; see RLPower note) | RLPower | done |
| 1.7 continuity | `rlInt_continuousOn` (+ helper `rlInt_eq_unitInterval`); dominated convergence | RLCont | done |
| 1.8 semigroup | `rlInt a α (rlInt a β f) t = rlInt a (α+β) f t`, `t∈[a,b]` (Fubini + 1.6/Beta) | RLSemigroup | todo (deferred: not needed for Phases 3–4; see PROGRESS) |
| 1.9 order 1 | `rlInt_one : rlInt a 1 f t = ∫ s in a..t, f s` | RLDef | done |

## Phase 2 — Hadamard integral and boundary RL integrals (`HadamardFc/Had*.lean`)
| id | statement | status |
|---|---|---|
| 2.0 `hadInt` **[MAIN def]** | `hadInt` (HadDef) | done |
| 2.1 transfer | `hadInt_eq_rlInt` (0≤τ) + `hadInt_eq_rlInt'` (t≥1, τ=log t); no continuity hyp needed | HadDef/HadBasic | done |
| 2.2 continuity | `hadInt_continuousOn` (on `[1,b]`) | HadBasic | done |
| 2.3 sup bound | `hadInt_abs_le_of_le` : `|hadInt α f t| ≤ C(log t)^α/Γ(α+1)` | HadBasic | done |
| 2.4 linearity | `hadInt_add/sub/const_mul/neg` (via transfer) | HadBasic | done |
| 2.5 order 1 | `hadInt_one` (+ `hadInt_self`) | HadDef | done |
| 2.6 power | `hadInt_rpow_log` (needs t>1) | HadBasic | done |
| 2.7 semigroup | `hadInt α (hadInt β f) = hadInt (α+β) f` on `[1,e]` | — | todo (deferred with 1.8 to Phase 5) |
| 2.8 boundary bound | = `rlInt_abs_le_of_le` with `a=1`; no new lemma | RLBound | done |
| 2.9 `|A| ≤ ω`, `|B| ≤ ω̄` | `abs_A_le_ω`, `abs_B_le_ωbar` (+ helper `abs_rlInt_logpow_le`, `one_le_γ₁/₂`) | OpConstants | done |

## Phase 3 — Operator, contraction, existence–uniqueness (`HadamardFc/Op*.lean`, `Banach.lean`)
| id | statement | status |
|---|---|---|
| 3.0 constants **[MAIN def]** | `BVPData` structure + `γ₁ γ₂ A B Δ ω ωbar M W₁ W₂ Ξ` | OpConstants | done |
| 3.1 `Φ` **[MAIN def]** | `Φ1,Φ2` as (3.13)/(3.14) with `h1,h2`; `X1 = k1·ᴴI¹u(e) − ᴴI^{α1}h1(e) − Σ λi I^{δi}_1[k2 ᴴI¹v − ᴴI^{α2}h2](θi)`, `X2` sym.; `Φ1 = (log t)^(γ1-1)/Δ (X1 + A X2) − k1 ᴴI¹u(t) + ᴴI^{α1}h1(t)`, `Φ2 = (log t)^(γ2-1)/Δ (X2 + B X1) − k2 ᴴI¹v(t) + ᴴI^{α2}h2(t)` | OpDef | done |
| 3.2 linearity of `Φ` | `Φ₁_sub`/`Φ₂_sub`: `Φᵢ p t − Φᵢ q t = Φᵢ (p−q) t` (+ `X₁_sub`/`X₂_sub`); helpers `rlInt_congr`, `rlInt_kHadSub_sub` | OpLinear | done |
| 3.3 continuity | `Φ₁_continuousOn`/`Φ₂_continuousOn`: `ContinuousOn (Φᵢ u v h₁ h₂) [1,e]` (Xᵢ constant in t; combine `(log t)^{γ-1}`, `ᴴI¹`, `ᴴI^α` pieces) + `continuousOn_logpow` | OpCont | done |
| 3.4 key bound | `abs_Φ₁_le`/`abs_Φ₂_le`: `|Φ1 t|≤M·a1+W1·a2`, `|Φ2 t|≤M·a2+W2·a1` on `[1,e]` (needs `Δ≠0`), `a1=|k1|Bu+Bh1/Γ(α1+1)`, `a2=|k2|Bv+Bh2/Γ(α2+1)`; built on `abs_X₁_le`/`abs_X₂_le` (`|X1|≤a1+ω·a2`, `|X2|≤a2+ω̄·a1`) + helpers `abs_kHadSub_le`, `abs_sum_rlInt_le`, `abs_hadInt_le`, `abs_hadInt_one_le`, `ω_nonneg`, `ωbar_nonneg` | OpBound | done |
| 3.5 `F` **[MAIN def]** | `Cf=C(Icc 1 e,ℝ)`, `Pair=WithLp 1 (Cf×Cf)`, `ext`=IccExtend, `JointCont`=(H1); `Fop`=self-map via `F₁cm`/`F₂cm` (continuity from `Φᵢ_continuousOn`+`continuousOn_comp_nonlin`) | OpSelfMap | done |
| 3.6 `F` well-defined | folded into `Fop` (its components are `ContinuousMap`s) | OpSelfMap | done |
| 3.7 Lipschitz **[MAIN thm]** | `Fop_lipschitz` (hΔ): (H1 `JointCont`, H2 `LipOn`, 0≤L,0≤L̄) ⇒ `‖Fop p − Fop q‖ ≤ Ξ ‖p − q‖`. Proof: componentwise sup-norm (`ContinuousMap.norm_le`), `Φᵢ_sub`+`abs_Φᵢ_le` pointwise, final `field_simp;ring` slack `=|k₁|(M+W₂)Bv+|k₂|(M+W₁)Bu ≥0` | OpBanach | done |
| 3.8 existence–uniqueness **[MAIN thm]** | `exists_unique_fixedPoint` (hΔ, H1, H2, `Ξ<1`) ⇒ `∃! p, Fop p = p` via `ContractingWith` (K=Ξ.toNNReal); `LipschitzWith` over all of `Pair`, no ball needed | OpBanach | done |
| 3.9 validation **[MAIN thm]** | `fixedPoint_boundary` (hΔ): a fixed point `(u,v)` gives `u(1)=0`, `u(e)=Σλᵢ(I^{δᵢ}v)(θᵢ)`, `v(1)=0`, `v(e)=Σμⱼ(I^{σⱼ}u)(ηⱼ)`. `u(e)` algebra closes because `Δ=1−AB`; helper `boundary_alg`/`boundary_alg₂` | OpValidation | done |

## Phase 4 — Ulam–Hyers stability, integral formulation
| id | statement | status |
|---|---|---|
| 4.1 **[MAIN thm]** | `ulamHyers` (hΔ, H1, H2, `Ξ<1`, `εᵢ≥0`, `νᵢ` continuous with `|νᵢ|≤εᵢ`): if `p=(x,y)` satisfies the perturbed system `x=Φ₁(x,y,f(·,x,y)+ν₁,g(·,x,y)+ν₂)`, `y=Φ₂(…)` on `[1,e]`, then any fixed point `q` of `Fop` has `‖p−q‖ ≤ c_f·ε₁ + c_g·ε₂`. Constants `c_f`/`c_g` (defs, integral form). Proof: `p−Fop p = Φ(0,0,ν₁,ν₂)` via `Φᵢ_sub`, bound by `abs_Φᵢ_le` (Bu=Bv=0), then a-posteriori `(1−Ξ)‖p−q‖ ≤ ‖p−Fop p‖` from `Fop_lipschitz`+triangle. **`(1−Ξ)` constants REPLACE the paper's G/B/D argument** (PAPER_ISSUES #1); `ν∈C` not `C¹` (PAPER_ISSUES #2). **Integral form** — linked to the paper's differential definition via Lemma 3.1 (Phase 5). | OpStability | done |
| 4.1b corollary **[finalized]** | `ulamHyers_exists` (paper's Def. 2.9 form): `∃! q, Fop q = q ∧ ‖p−q‖ ≤ c_f·ε₁+c_g·ε₂` (uses `exists_unique_fixedPoint`) | OpStability | done |
| 4.2 generalized UH | `generalizedUlamHyers`: the bound `β(ε₁,ε₂)=c_f·ε₁+c_g·ε₂` is `Continuous`, `β(0,0)=0`, and `‖p−q‖ ≤ β(ε₁,ε₂)` | OpStability | done |
| 4.3 Ulam–Hyers–Rassias **[MAIN thm]** | `ulamHyersRassias`: `φ`-weighted perturbation `|νᵢ|≤εᵢ·φᵢ` (ineq (2.3)), each `φᵢ` `MonotoneOn [1,e]` (increasing part of (H3)) ⇒ `‖p−q‖ ≤ c_f·ε₁·φ₁(e) + c_g·ε₂·φ₂(e)` (Def. 2.11, `φ(e)` for the paper's inconsistent `φ(t)`; PAPER_ISSUES #5). Corollary of 4.1 with `εᵢ↦εᵢφᵢ(e)` via monotonicity. **`ᴴI^α φ ≤ λ_φ φ` part of (H3) unused** in sup-norm form. | OpStability | done |
| 4.3b generalized UHR | `generalizedUlamHyersRassias` (Def. 2.12, `ε=1`): `|νᵢ|≤φᵢ` ⇒ `‖p−q‖ ≤ c_f·φ₁(e)+c_g·φ₂(e)` | OpStability | done |

> **Note (write-up).** `ulamHyersRassias`/`generalizedUlamHyersRassias` are the **sup-norm** form: the
> φ-weighted perturbation is bounded uniformly by `φᵢ(e)` (the max of the increasing `φᵢ` on `[1,e]`),
> so UHR reduces to `ulamHyers` with `εᵢ ↦ εᵢ·φᵢ(e)`. This uses only the *increasing* part of (H3).
> A genuinely **pointwise** version `|x(t) − u(t)| ≤ c·εᵢ·φᵢ(t)` for each `t∈[1,e]` — which would use
> the full (H3) hypothesis `ᴴI^α φ ≤ λ_φ φ` and a pointwise (rather than sup-norm) contraction estimate
> — is **future work, optional** (see PAPER_ISSUES #5 for why the paper's own pointwise statement is
> dimensionally inconsistent).

## Phase 5 — Hilfer–Hadamard derivative and Lemma 3.1 — **Option B (parametrized mild-solution); timebox ≈3 weeks**
Direction order (we): first `fixed point of Fop ⇒ (u,v) solves BVP (1.1)–(1.2)`, then `BVP solution in the
class ⇒ fixed point` (fallback = Option C: the first direction + Phase 3). Non-vacuity is a MAIN target:
the Phase-3 fixed point lies in the solution class under (H1) (+ minimal smoothness if needed).
| id | statement | file | status |
|---|---|---|---|
| 1.8 RL semigroup | `rlInt_semigroup` (hα,hβ,hat, `ContinuousOn f [a,t]`): `I^α_a (I^β_a f) = I^{α+β}_a f`. Fubini over the triangle `a≤r≤s≤t` via `integrable_prod_iff` (prod-integrability `sgKer_integrable`) + `integral_integral_swap`; inner `s`-integral closed by `kernel_s_integral` (from `rlInt_rpow`). | RLSemigroup | done |
| 2.7 Hadamard semigroup | `hadInt_semigroup` (hα,hβ,`0≤τ`, `ContinuousOn f [1,e^τ]`): `ᴴI^α(ᴴI^β f)(e^τ) = ᴴI^{α+β}f(e^τ)`. Transfer of 1.8 via `hadInt_eq_rlInt` (KEY STRATEGY). | HadSemigroup | done |
| 5.0 | function space = **Option B**; `⟹`-regularity = **concrete C² form** | — | design fixed |
| 5.1 `δ`, `ᴴD^{α,β}`, `seqD`, `SolvesBVP` **[MAIN defs]** | `eulerδ f = t·f'`; `hhD2 α β = ᴴI^{β(2-α)}δ²ᴴI^{(2-α)(1-β)}` (ᴴD^{α,β}, n=2); `hhD1 α β = ᴴI^{β(2-α)}δ ᴴI^{(2-α)(1-β)}` (ᴴD^{α-1,β}, n=1); `seqD α β k = hhD2 + k·hhD1`; `SolvesBVP h₁ h₂ u v` = system (3.1) **on `Ioo 1 e`** + BC (1.2) at `1,e`; `HilferReg α β u` = `ᴴI^{2-γ}u ∈ C¹[1,e] ∧ C²(Ioc 1 e)` (sharp class, = paper `AC²_δ`; C² on closed interval would empty the class). | HHDeriv | **defs done (ODE domain `Ioo 1 e`, `HilferReg` added)** |
| 5.2a δ-calculus atoms | `eulerδ_log_rpow`: `δ(log t)^p = p(log t)^{p-1}` (t>1); `eulerδ_hadInt_one`: `δ(ᴴI¹g)=g` (FTC, caller supplies integrability/meas/continuity). Power-integral atom `hadInt_rpow_log` already in HadBasic. | HadDeriv | **done (axiom-clean)** |
| 5.2 inversion `ᴴD^{α,β} ᴴI^α h = h` (+ `seqD(Φ₁)=h₁`) | Route (RL, transfer to Hadamard): collapse `ᴴI^{2-γ}ᴴI^α h = ᴴI^{2-κ}h` (2.7), `δ²ᴴI^{2-κ}h = δ(ᴴI^{1-κ}h)` (FTC), reduce to **RL fractional FTC** `I^κ(D I^{1-κ}G)=G` (G=h∘exp∈C¹) via Caputo split `D I^{1-κ}G = I^{1-κ}G' + G(0)σ^{-κ}/Γ(1-κ)`. Then `I^κ(…) = (G-G(0)) + G(0) = G`. Ingredients: **(b) `rlInt_rpow_neg`** `I^κ[σ^{-κ}]=Γ(1-κ)` ✓; **(c) `rlInt_caputo`** `I^κ I^{1-κ}G'=G-G(0)` ✓ (C¹ ver.); **de-risk capstone `rlInt_frac_inv`** `I^κ(D I^{1-κ}G)=G` given (a)+(c)+2 integrabilities ✓ (composition validated); helpers `rlInt_congr_Ioo`, `rlInt_add_of_int` ✓. **(a)** `D I^{1-κ}G = I^{1-κ}G'+G(0)σ^{-κ}/Γ(1-κ)` — remaining; **the route** (FTC-2 + power rule + semigroup + FTC-right, avoids singular Leibniz); state for **AC G** (G' integrable, singular at 0). **Integrable-fn semigroup ✓** (`rlInt_one_semigroup_int` `I^α(I¹f)=I^{α+1}f`, L¹; helpers `rlInt_swap_of_integrable`, `sgKer_one_integrable`, RLSemigroupInt). **Complementary outer-order-1 semigroup ✓** (`rlInt_one_semigroup_int'` `I¹(I^β f)=I^{1+β}f`, L¹, singular inner kernel via `integrable_prod_iff'`/`sgKer_outerOne_integrable`; helpers `leftKernel_intervalIntegrable`, `integral_leftKernel`) — gives `I¹(I^{1-κ}G')=I^{2-κ}G'`. **(a) C¹ version DONE** (`rlInt_hasDerivAt_caputo`, axiom-clean): for `G∈C¹[0,T]` (explicit `G'` cont on **closed** `[0,T]`), `HasDerivAt (I^{1-κ}G) (I^{1-κ}G' σ + G(0)σ^{-κ}/Γ(1-κ)) σ` on `Ioo 0 T`. Proof = `rlInt_sub_split` + power-rule (`Real.hasDerivAt_rpow_const`, `(1-κ)/Γ(2-κ)=1/Γ(1-κ)`) + FTC-right on `w=I^{1-κ}G'` (cont via `rlInt_continuousOn`; `I^{2-κ}G'=I¹w` by `rlInt_one_semigroup_int'`). **Decision**: lemma31_mpr uses **C¹ forcing** (`h₁,h₂∈C¹`), so `G=h∘exp∈C¹`, `G'` cont up to 0 — the C¹ (a) suffices; the general AC/singular-`G'` (a) [`G'` only on `Ioc 0 T`; needs `w`-continuity-via-split + `w∈L¹` Tonelli] is **deferred to ⟹**. Next: lemma31_mpr. **NB** (paper pp.25857-9, verified): `seqD` does *not* annihilate `(log t)^{γ-1}` (`hhD2[·]=0` but `hhD1[·]≠0`); the `−k·ᴴI¹u` term of `Φ₁` compensates (eq. 3.9). **INVERSION DONE** (`hhD2_hadInt_eq`, axiom-clean): for `α>0, 0<(2-α)(1-β), 0<β(2-α)<1, h∈C¹[1,e]`, `ᴴD^{α,β}(ᴴI^α h)=h` on `Ioo 1 e`. Chain: step1 `ᴴI^{2-γ}(ᴴI^α h)=ᴴI^{2-κ}h` (`hadInt_semigroup`+`ring`); RL FTC `rlInt_frac_inv_C1` (`I^κ(D I^{1-κ}G)=G`, from (a)+semigroup+FTC-2+power rule); `δ`-bridges `eulerδ_comp_exp`,`eulerδ_hadInt_comp_exp`,`hadInt_comp_log_hasDerivAt`; `δ`-lowering `eulerδ_hadInt_succ` (`δ ᴴI^{ν+1}h=ᴴI^ν h`); C¹-transfer `contDiffOn_one_comp_exp` (G=h∘exp∈C¹ via `derivWithin`); capstone `hadInt_eulerδ_inv` (`ᴴI^κ δ ᴴI^{1-κ}h=h`); glue `eulerδ_congr_Ioo` (δ respects `Ioo`-agreement via `EventuallyEq.deriv_eq`), `hadInt_congr_Ioo`. **Degenerate edge cases** (`α=2`⇒κ=0, `β=0`⇒κ=0, `β=1`⇒2-γ=0) are excluded by the hyps and must be flagged at lemma31_mpr. Next: lemma31_mpr. | HadInversion | **inversion DONE (axiom-clean); lemma31_mpr assembly todo** |
| 5.3a Lemma 3.1 `⟸` **[MAIN; forcing C¹ ]** (FIRST) | `lemma31_mpr` (hΔ, **h₁,h₂∈C¹** on [1,e] — needed so the pointwise ODE `seqD(Φ₁)=h₁` on Ioo 1 e is genuinely true; merely-continuous forcing ⇒ `D^κ h₁` may not exist pointwise ⇒ `deriv` junk ⇒ false; per-component non-degen `β_i(2−α_i)>0`, `(2−α_i)(1−β_i)>0`): `u=Φ₁ u v h₁ h₂ ∧ v=Φ₂ …` (ptwise on [1,e]) ⇒ `SolvesBVP h₁ h₂ u v ∧ HilferReg α₁ β₁ u ∧ HilferReg α₂ β₂ v`. BVP (1.1) = corollary with `h=f/g(·,u,v)`. **DONE (axiom-clean).** Built via a **generic shape layer** (`HadLemma31`): the ODE `seqD w = h` holds for any `w = c·(log)^{γ−1} − k·ᴴI¹w + ᴴI^α h` on Ioo (boundary const `c` immaterial) — `hadInt_p_logform`→`eulerδ_hadInt_p_logform` (D1)→`eulerδ_eulerδ_hadInt_p_logform` (D2: `δ²w=−kδw+δ(ᴴI^{1−κ}h)`)→`seqD_eq_of_logform` (one `hadInt_add_of_int` split, `hadInt_eulerδ_inv`, `±kᴴI^κ(δw)` cancel). Both `seqD_Φ₁_eq`/`seqD_Φ₂_eq` are instances. Boundary = `boundary_of_phi` (3.9). Regularity (`HadReg`): endpoint-extension atoms `contDiffOn_one_Icc/Ioc_of_hasDerivAt`, `contDiffOn_two_Ioc_of_hasDerivAt` (via `hasDerivWithinAt_Ici/Iic_of_tendsto_deriv`), `hadInt_p_logform_hasDerivAt`, `oneSubκ_caputoDeriv_continuousOn_Ioc` ⇒ generic `hilferReg_of_logform` (C¹[1,e] from `δw=D1` extending to `1`; C²(1,e] only, blocked at `1` by forcing's `(log t)^{−κ}`). | HadInversion, HadSeqAtoms, HadLemma31, OpValidation, HadReg | **done** |
| 5.3b non-vacuity **[MAIN]** | needs **extra smoothness beyond H1**: `f,g` **jointly C¹** (`ContDiffOn ℝ 1 (fun p:ℝ×ℝ×ℝ => f p.1 p.2.1 p.2.2) _`). **Not** stated as "`t↦f(t,u(t),v(t))` is C¹": that composite is only **AC** (`u′∼(log t)^{γ-2}` at `t=1`); joint-C¹-of-f + AC-of-(u,v) is exactly what makes `ᴴI^{1-κ}h ∈ C¹(Ioc 1 e)` so the 2nd `δ` in `seqD(ᴴI^α h)` applies (κ=β(2-α)). Phase-3 fixed point ⇒ genuine solution of (1.1)-(1.2): `u=F₁` is `u=Φ₁ u v f(·,u,v) g(·,u,v)`, apply 5.3a. **AC route (finalized `HadamardAC` predicate)**: the forcing `h=f(·,u,v)` is continuous on `[1,e]` but only C¹ on `Ioc 1 e` (its `δ`-derivative `(log t)^{γ-2}·…` blows up at `t=1`), so 5.3a's `ContDiffOn ℝ 1 h [1,e]` forcing hyp must weaken to `HadamardAC h` = `ContinuousOn h [1,e] ∧ ContDiffOn ℝ 1 h (Ioc 1 e) ∧ IntervalIntegrable (σ↦derivWithin h [1,e] (exp σ)·exp σ) 0 1`. This needs the **AC Caputo FTC** (deferred from 5.2): `rlInt_hasDerivAt_caputo` for `G'` cont on `Ioc 0 T` + L¹ (not closed-interval cont). Two new analytic needs: (N1) **`w=I^{1-κ}G'` continuous on `Ioo 0 T`** — DONE `rlInt_continuousAt_Ioo_of_int` (RLContInt, axiom-clean): split `∫₀^σ=∫₀^δ+∫_δ^σ` at `δ=σ₀/2`, near part bounded-kernel DCT (`continuousAt_of_dominated_interval`, dominant `K·|G'|`), far part `rlInt_continuousOn` on `[δ,T]`; (N2) **`w∈L¹[0,σ]`** — TODO, via `integrable_posConvolution` with truncated kernel. Then propagate AC through `rlInt_hasDerivAt_caputo`→`eulerδ_hadInt_oneSubκ_*`/`oneSubκ_caputoDeriv_continuousOn_Ioc`→`seqD_eq_of_logform`/`hilferReg_of_logform`/`lemma31_mpr`. **DONE** (axiom-clean): N1/N2/N3 + `rlInt_continuousOn_Ioc` (RLContInt), AC Caputo FTC + L¹ fractional semigroup (RLSemigroupAC) + `rlInt_frac_inv_ac`/`HadamardAC`/`hadInt_eulerδ_inv_ac` (HadInversionAC), AC atoms + `lemma31_mpr_ac` (HadLemma31AC). **C1** `shape_hadamardAC` (HadShapeC1): the Φ-shape `c·(log)^{γ-1}−k·ᴴI¹w+ᴴI^α h` is `HadamardAC` (singular `δ`-deriv `σ^{γ-2}` is L¹ since γ>1). **C2** `comp_jointC1_hadamardAC` (HadForcingAC): jointly-C¹ `f` ∘ `HadamardAC (u,v)` is `HadamardAC` (multivariable chain rule `e^σ∂₁f+U′∂₂f+V′∂₃f`, sum of bounded·L¹). **`fixedPoint_solvesBVP`** + headline **`exists_unique_solution`** (OpSolvesBVP). | RLContInt, RLSemigroupAC, HadInversionAC, HadLemma31AC, HadShapeC1, HadForcingAC, OpSolvesBVP | **DONE (axiom-clean)** |
| 5.3c Lemma 3.1 `⟹` **[MAIN]** (mp direction) | `lemma31_mp` (hΔ, per-component `κ/γ` non-degen, **`h₁,h₂` continuous** on `[1,e]`, `hu/hvcont`, `HilferReg` both, **`DeltaAC` both**, `SolvesBVP`): ⇒ `u=Φ₁ ∧ v=Φ₂` on `[1,e]`. **DONE (axiom-clean).** **One-sided `δ` fix** (replaces the earlier *vacuous* `HadamardAC(δw)`): `δw=δ(ᴴI^{2-γ}u)` is genuinely discontinuous at `t=1` (two-sided `deriv`; `ᴴI^{2-γ}u≡0` below `1`, `∼c·log` above), so `DeltaAC α β u := ∃ G, HadamardAC G ∧ (∀t∈Ioo 1 e, δ(ᴴI^{(2-α)(1-β)}u) t = G t)` (agreement on the **open** interval). The shape `w` of a genuine solution satisfies it: `shape_delta_hadamardAC`/`shape_delta_eq` (HadDeltaReg) — `N:=c·Γγ−k·ᴴI^{2-γ}w+ᴴI^{1-κ}h` is HadamardAC (cont [1,e]; C¹ Ioc; `δ²w=δN∈L¹` near 1, `σ^{-κ}` integrable as κ<1 + `rlInt_intervalIntegrable_of_int`) and `=δw` on Ioo (`eulerδ_hadInt_p_logform`). Forward atoms (HadFwdInv) reworked to take `DeltaAC`: `hadInt_one_eulerδ_sub_ac` (AC order-1 FTC), `hadInt_γm1_eulerδ_eq` (`ᴴI^{γ-1}G=u`, congr δw↦G on Ioo), `hadInt_α_hhD2_eq` (`ᴴI^α(hhD2 u)=u−G(1)/Γγ·(log)^{γ-1}`; `δ²W=δG` on Ioo via equal-on-open-set⇒equal-deriv), reusing `hadInt_α_hhD1_eq` + L¹ semigroup (RLSemigroupGen). Assembly (HadLemma31Mp): `forward_shape` (apply `ᴴI^α` to `seqD u=h`, rearrange `hhD2 u=h−k·ᴴI^κ G` [RHS continuous on **closed** [1,e] ∵ `ᴴI^κ G` cont], invert); extend `Ioo→Icc` (`Set.EqOn.of_subset_closure`); pin `cu=(X₁+A·X₂)/Δ` via boundary 2×2 (`Δ≠0`). **`SolClass P u v`** = `C(J)` + `HilferReg` both + `DeltaAC` both (single predicate; regularity used by `lemma31_mp`). | HadDeltaReg, HadFwdInv, RLSemigroupGen, HadLemma31Mp | **DONE (axiom-clean)** |
| 5.3d headline **existence+uniqueness in `SolClass`** **[MAIN]** | `exists_unique_solClass` (hΔ, H1, H2, `Ξ<1`, `f,g` jointly C¹, κ/γ non-degen): ∃ `(u,v)∈SolClass` solving the nonlinear BVP `seqD u=f(·,u,v)`, `seqD v=g(·,u,v)`, **unique on `J=[1,e]`** (`EqOn`) among all `SolClass` solutions. **DONE (axiom-clean).** Existence side (`fixedPoint_solvesBVP`, OpSolvesBVP) now also outputs `DeltaAC` both (via `shape_delta_hadamardAC`) ⇒ the Banach fixed point lands in `SolClass`. Uniqueness bridge (HadUnique): a 2nd `SolClass` solution `(u',v')` satisfies `u'=F₁(u',v')`, `v'=F₂(u',v')` on `[1,e]` (`lemma31_mp`, forcing continuity free from H1); bundle as a `Pair` ⇒ `Fop` fixed point ⇒ `=p` by `exists_unique_fixedPoint`. Needs `F₁/F₂_congr_EqOn` (`Φ₁/Φ₂` depend on args only via `[1,e]`-values: `hadInt_congr_Ioo`/`rlInt_congr`). `lemma31_mp` weakened to **continuous** forcings (only `.1` ever used) — no `HadamardAC` forcing needed for the nonlinear uniqueness. | HadUnique | **DONE (axiom-clean)** |

## Phase 6 — optional: Krasnoselskii existence (Thm 3.2); needs Schauder ⇒ external dependency, is an external dependency.

## Paper notes (checked while reading; none contradicts the task brief)
1. Operator (3.13)–(3.14), A, B, ω, ω̄, M, W1, W2, Ξ: match the brief exactly. `Ξ` re-derived from Step II (3.21)+(3.22).
2. Thm 4.1 constants `G_i, B_i, D` come from solving a 2×2 system; "by (3.20), (G1+B1)/D>0" is asserted without
   proof. We use the cleaner constants in 4.1 above (valid since `Ξ<1`); the theorem *statement* (∃ constant vector `c>0`) is unchanged.
3. Remark 2.14 says `ν_i ∈ C`, Thm 4.1 proof says `ν_i ∈ C¹`. We use `C`.
4. Typos: "`A ≤ ω`" should be `|A| ≤ ω`; (3.7) has `Γ(α)` for `Γ(α1)`; (H2) reuses `u_i,v_i` for two different roles.
5. Lemma 3.1 ("`u,v ∈ C` solve (3.1) iff (3.2)–(3.3)"): the ⇒ direction uses Thm 2.6, which needs `ᴴI^{2-γ}u ∈ AC²_δ`,
   not implied by `u ∈ C`; the ⇐ direction needs `ᴴD^{α,β}ᴴI^{α}h = h`, which for merely continuous `h` and
   `β>0` requires `ᴴI^{1-κ}h` (κ=β(2-α)) to be AC. This is the Phase 5 regularity issue; the existence/stability
   theorems in Phases 3–4 are unaffected (they only concern the integral system).
6. Interior orders (Phase 5 only): our differential results assume `0<βᵢ(2−αᵢ)`, `0<(2−αᵢ)(1−βᵢ)` (⟺ `1<αᵢ<2`,
   `0<βᵢ<1`); the paper allows `βᵢ∈[0,1]`, `αᵢ∈(1,2]`. At a boundary order `(2−α)(1−β)=0` and `hadInt 0 f=0` in
   Lean (`Γ(0)⁻¹=0`, so order 0 is the zero map not the identity), so `ᴴD^{α,β}` would not match the paper's
   boundary operator. Paper examples: 5.1 is strictly interior; 5.2 has `β₂=1` (γ₂=2), covered by the
   integral-level/stability results but not by `exists_unique_solClass`. Full detail in PAPER_ISSUES.md #6.
