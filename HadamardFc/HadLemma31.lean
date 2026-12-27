import HadamardFc.HadSeqAtoms
import HadamardFc.OpValidation
import HadamardFc.OpCont

/-!
# Lemma 3.1, direction `⟸` (`lemma31_mpr`) — Phase 5.3a [MAIN, approved]

If `(u,v)` solves the factored integral equations `u = Φ₁(u,v,h₁,h₂)`, `v = Φ₂(…)` on `[1,e]`
(with `h₁,h₂ ∈ C¹`, `Δ ≠ 0`, and the non-degeneracy `κ_i = β_i(2−α_i) ∈ (0,1)`,
`2−γ_i = (2−α_i)(1−β_i) > 0`), then `(u,v)` solves the sequential Hilfer–Hadamard BVP (3.1)+(1.2).

The ODE `seqD(Φ₁) = h₁` is proved by the `(★)/(★★)` cancellation: writing
`w₀ = ᴴI^{2−γ}Φ₁ = c₀Γ(γ)·log − k₁ᴴI^{3−γ}u + ᴴI^{2−κ}h₁`, the fixed-point relation makes
`δw₀` continuous, so `hhD2(Φ₁) = −k₁·hhD1(Φ₁) + h₁` and `seqD(Φ₁) = hhD2(Φ₁) + k₁hhD1(Φ₁) = h₁`.
This file first builds the `HasDerivAt` atoms for the `w₀` calculus.
-/

namespace HadamardFc

open scoped Real
open Set MeasureTheory

/-- **`HasDerivAt` form of `eulerδ_hadInt_succ`.** For `ν > 0` and `h` continuous on `[1,e]`,
`ᴴI^{ν+1}h` is differentiable on `Ioo 1 e` with derivative `ᴴI^ν h t / t` (so `δ(ᴴI^{ν+1}h) = ᴴI^ν h`).
Built from `rlInt_hasDerivAt_succ` through the `hadInt_comp_log_hasDerivAt` bridge. -/
lemma hadInt_succ_hasDerivAt {ν : ℝ} (hν : 0 < ν) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 1 (Real.exp 1))) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt (hadInt (ν + 1) h) (hadInt ν h t / t) t := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have hτmem : Real.log t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.log_pos ht.1, by rw [← Real.log_exp 1]; exact Real.log_lt_log htpos ht.2⟩
  have hge : ContinuousOn (fun ρ => h (Real.exp ρ)) (Set.Icc 0 1) := by
    have := continuousOn_comp_exp (by norm_num : (1 : ℝ) ≤ Real.exp 1) hh
    rwa [Real.log_exp] at this
  have hval : rlInt 0 ν (fun ρ => h (Real.exp ρ)) (Real.log t) = hadInt ν h t := by
    rw [(hadInt_eq_rlInt ν h hτmem.1.le).symm, Real.exp_log htpos]
  have hsucc := rlInt_hasDerivAt_succ hν hge (Real.log t) hτmem
  have hbridge := hadInt_comp_log_hasDerivAt hτmem.1 hsucc
  rw [Real.exp_log htpos, hval] at hbridge
  exact hbridge

/-- **`HasDerivAt` for `ᴴI^{1−κ}h` with `C¹` forcing** (via the Caputo decomposition). For
`0 < κ < 1` and `h ∈ C¹[1,e]`, `ᴴI^{1−κ}h` is differentiable on `Ioo 1 e`. Only existence of the
derivative is needed downstream (the explicit value is `eulerδ(ᴴI^{1−κ}h)`), so we record the raw
`HasDerivAt`. -/
lemma hadInt_oneSubκ_hasDerivAt {κ : ℝ} (hκ1 : κ < 1) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Set.Icc 1 (Real.exp 1))) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      HasDerivAt (hadInt (1 - κ) h)
        ((rlInt 0 (1 - κ) (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ)
            (Real.log t) + h 1 * (Real.log t) ^ (-κ) / Real.Gamma (1 - κ)) / t) t := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have hτmem : Real.log t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.log_pos ht.1, by rw [← Real.log_exp 1]; exact Real.log_lt_log htpos ht.2⟩
  obtain ⟨hGcont, hGderiv, hG'cont⟩ := contDiffOn_one_comp_exp hh
  have hcap := rlInt_hasDerivAt_caputo hκ1 hGcont hGderiv hG'cont (Real.log t) hτmem
  have hbridge := hadInt_comp_log_hasDerivAt hτmem.1 hcap
  rw [Real.exp_log htpos, Real.exp_zero] at hbridge
  exact hbridge

/-- **Order form of `hadInt_succ_hasDerivAt`.** For `μ > 1`, `D(ᴴI^μ h) = (ᴴI^{μ−1} h)/t` on
`Ioo 1 e`. (Reindexed `ν = μ−1`.) -/
lemma hadInt_order_hasDerivAt {μ : ℝ} (hμ : 1 < μ) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 1 (Real.exp 1))) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt (hadInt μ h) (hadInt (μ - 1) h t / t) t := by
  intro t ht
  have hd := hadInt_succ_hasDerivAt (ν := μ - 1) (by linarith) hh t ht
  rwa [show μ - 1 + 1 = μ by ring] at hd

/-- **Caputo value of `δ(ᴴI^{1−κ}h)`.** For `h ∈ C¹[1,e]` and `t ∈ Ioo 1 e`,
`eulerδ(ᴴI^{1−κ}h) t = ᴴ(rlInt-form) + h(1)·(log t)^{−κ}/Γ(1−κ)`. Just `eulerδ = t·deriv` applied to
`hadInt_oneSubκ_hasDerivAt`. -/
lemma eulerδ_hadInt_oneSubκ_value {κ : ℝ} (hκ1 : κ < 1) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Set.Icc 1 (Real.exp 1))) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt (1 - κ) h) t
        = rlInt 0 (1 - κ) (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ)
            (Real.log t) + h 1 * (Real.log t) ^ (-κ) / Real.Gamma (1 - κ) := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have hhd := hadInt_oneSubκ_hasDerivAt hκ1 hh t ht
  unfold eulerδ
  rw [hhd.deriv, mul_div_assoc', mul_comm t, mul_div_assoc, div_self htpos.ne', mul_one]

/-- **Integrability of the singular `δ(ᴴI^{1−κ}h)` term against the `κ`-kernel.** Needed for the one
`hadInt_add_of_int` split in the `seqD(Φ₁)=h₁` assembly. The integrand equals, on `(0,log t)`, the
Caputo form `(log t−σ)^{κ−1}·(ᴴI^{1−κ}G' σ + h(1)σ^{−κ}/Γ(1−κ))` (continuous part + `betaKernel`). -/
lemma eulerδ_hadInt_oneSubκ_kernel_integrable {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Set.Icc 1 (Real.exp 1))) {t : ℝ} (ht : t ∈ Set.Ioo 1 (Real.exp 1)) :
    IntervalIntegrable
      (fun σ => (Real.log t - σ) ^ (κ - 1) * eulerδ (hadInt (1 - κ) h) (Real.exp σ))
      volume 0 (Real.log t) := by
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have hτ0 : (0 : ℝ) < Real.log t := Real.log_pos ht.1
  have hτ1 : Real.log t ≤ 1 := by rw [← Real.log_exp 1]; exact Real.log_le_log htpos ht.2.le
  have hβ : (0 : ℝ) < 1 - κ := by linarith
  obtain ⟨_, _, hG'cont⟩ := contDiffOn_one_comp_exp hh
  set G' := fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ with hG'def
  -- `hint_w` (continuous part) + `hint_p` (betaKernel)
  have hint_w : IntervalIntegrable (fun σ => (Real.log t - σ) ^ (κ - 1) * rlInt 0 (1 - κ) G' σ)
      volume 0 (Real.log t) :=
    (rlKernel_intervalIntegrable hκ0).mul_continuousOn (by
      rw [Set.uIcc_of_le hτ0.le]
      exact (rlInt_continuousOn hβ hG'cont).mono (Set.Icc_subset_Icc le_rfl hτ1))
  have hint_p : IntervalIntegrable
      (fun σ => (Real.log t - σ) ^ (κ - 1) * (h 1 * σ ^ (-κ) / Real.Gamma (1 - κ)))
      volume 0 (Real.log t) := by
    have heq : (fun σ => (Real.log t - σ) ^ (κ - 1) * (h 1 * σ ^ (-κ) / Real.Gamma (1 - κ)))
        = fun σ => h 1 / Real.Gamma (1 - κ) * ((Real.log t - σ) ^ (κ - 1) * σ ^ (-κ)) := by
      funext σ; ring
    rw [heq]; exact (betaKernel_intervalIntegrable hκ0 hκ1 hτ0).const_mul _
  have hcombined : IntervalIntegrable
      (fun σ => (Real.log t - σ) ^ (κ - 1) * rlInt 0 (1 - κ) G' σ
        + (Real.log t - σ) ^ (κ - 1) * (h 1 * σ ^ (-κ) / Real.Gamma (1 - κ)))
      volume 0 (Real.log t) := hint_w.add hint_p
  refine hcombined.congr_uIoo ?_
  rw [Set.uIoo_of_le hτ0.le]
  intro σ hσ
  dsimp only
  have hσe : Real.exp σ ∈ Set.Ioo 1 (Real.exp 1) :=
    ⟨Real.one_lt_exp_iff.mpr hσ.1,
      Real.exp_lt_exp.mpr (lt_of_lt_of_le hσ.2 hτ1)⟩
  rw [eulerδ_hadInt_oneSubκ_value hκ1 hh (Real.exp σ) hσe, Real.log_exp, ← hG'def]
  ring

/-! ## Generic `⟸` core (proved once; both components are instances)

Every quantity the ODE `seqD w = h` needs is captured by the *shape* `w = c·(log)^{γ−1} − k·ᴴI¹w +
ᴴI^α h` on `Ioo 1 e` (`γ = α+2β−αβ`). The boundary constant `c` is immaterial to the equation (it
sits on `(log)^{γ−1}`, which `δ²` kills), so one generic proof serves both `Φ₁` and `Φ₂`. -/

/-- **(K1, generic)** Push `ᴴI^{2−γ}` through the shape function. -/
lemma hadInt_p_logform {α β k c γ : ℝ} (hγeq : γ = α + 2 * β - α * β) (hγ1 : 1 ≤ γ)
    (hα : 1 < α) (hp : 0 < (2 - α) * (1 - β)) {w h : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1))) (hh : ContinuousOn h (Set.Icc 1 (Real.exp 1))) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      hadInt ((2 - α) * (1 - β))
          (fun s => c * (Real.log s) ^ (γ - 1) - k * hadInt 1 w s + hadInt α h s) t
        = c * Real.Gamma γ * Real.log t - k * hadInt ((2 - α) * (1 - β) + 1) w t
          + hadInt ((2 - α) * (1 - β) + α) h t := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have ht1 : (1 : ℝ) ≤ t := ht.1.le
  have hτ : (0 : ℝ) ≤ Real.log t := Real.log_nonneg ht1
  have h1e : (1 : ℝ) ≤ Real.exp 1 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hsub : Set.Icc 1 t ⊆ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc_right ht.2.le
  have hexp : t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
  have hcontW : ContinuousOn w (Set.Icc 1 (Real.exp (Real.log t))) := by
    rw [← hexp]; exact hw.mono hsub
  have hcontH : ContinuousOn h (Set.Icc 1 (Real.exp (Real.log t))) := by
    rw [← hexp]; exact hh.mono hsub
  set p := (2 - α) * (1 - β) with hpdef
  have hP1 : ContinuousOn (fun s => c * (Real.log s) ^ (γ - 1)) (Set.Icc 1 t) :=
    ((BVPData.continuousOn_logpow hγ1).const_mul c).mono hsub
  have hP2 : ContinuousOn (fun s => k * hadInt 1 w s) (Set.Icc 1 t) :=
    ((hadInt_continuousOn one_pos h1e hw).const_mul k).mono hsub
  have hP3 : ContinuousOn (fun s => hadInt α h s) (Set.Icc 1 t) :=
    (hadInt_continuousOn (by linarith) h1e hh).mono hsub
  have hP12 : ContinuousOn (fun s => c * (Real.log s) ^ (γ - 1) - k * hadInt 1 w s) (Set.Icc 1 t) :=
    hP1.sub hP2
  have eadd : hadInt p (fun s => (c * (Real.log s) ^ (γ - 1) - k * hadInt 1 w s) + hadInt α h s) t
      = hadInt p (fun s => c * (Real.log s) ^ (γ - 1) - k * hadInt 1 w s) t
        + hadInt p (fun s => hadInt α h s) t := hadInt_add hp ht1 hP12 hP3
  have esub : hadInt p (fun s => c * (Real.log s) ^ (γ - 1) - k * hadInt 1 w s) t
      = hadInt p (fun s => c * (Real.log s) ^ (γ - 1)) t
        - hadInt p (fun s => k * hadInt 1 w s) t := hadInt_sub hp ht1 hP1 hP2
  rw [eadd, esub, hadInt_const_mul c (fun s => (Real.log s) ^ (γ - 1)) ht1,
      hadInt_2γ_logRpow hγeq (by linarith) hp t ht, hadInt_const_mul k (fun s => hadInt 1 w s) ht1,
      hexp, hadInt_semigroup hp one_pos hτ hcontW, hadInt_semigroup hp (by linarith) hτ hcontH]
  ring

/-- **(D1, generic)** First Euler derivative of `ᴴI^{2−γ}w` for a shape `w`. -/
lemma eulerδ_hadInt_p_logform {α β k c γ : ℝ} (hγeq : γ = α + 2 * β - α * β) (hγ1 : 1 ≤ γ)
    (hα : 1 < α) (hp : 0 < (2 - α) * (1 - β)) {w h : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1))) (hh : ContinuousOn h (Set.Icc 1 (Real.exp 1)))
    (hform : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      w t = c * (Real.log t) ^ (γ - 1) - k * hadInt 1 w t + hadInt α h t) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt ((2 - α) * (1 - β)) w) t
        = c * Real.Gamma γ - k * hadInt ((2 - α) * (1 - β)) w t
          + hadInt ((2 - α) * (1 - β) + α - 1) h t := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have htne : t ≠ 0 := htpos.ne'
  set p := (2 - α) * (1 - β) with hpdef
  have hK1 : ∀ s ∈ Set.Ioo 1 (Real.exp 1),
      hadInt p w s
        = c * Real.Gamma γ * Real.log s - k * hadInt (p + 1) w s + hadInt (p + α) h s := by
    intro s hs
    have hcongr : hadInt p w s
        = hadInt p (fun x => c * (Real.log x) ^ (γ - 1) - k * hadInt 1 w x + hadInt α h x) s :=
      hadInt_congr_Ioo hs.1.le (fun x hx => hform x ⟨hx.1, lt_of_lt_of_le hx.2 hs.2.le⟩)
    rw [hcongr, hadInt_p_logform hγeq hγ1 hα hp hw hh s hs]
  set w₀ := fun s => c * Real.Gamma γ * Real.log s - k * hadInt (p + 1) w s + hadInt (p + α) h s
    with hw₀def
  have hδeq : eulerδ (hadInt p w) t = eulerδ w₀ t := eulerδ_congr_Ioo hK1 t ht
  have hμ : 1 < p + α := by linarith
  have hd1 : HasDerivAt (fun s => c * Real.Gamma γ * Real.log s) (c * Real.Gamma γ * t⁻¹) t :=
    (Real.hasDerivAt_log htne).const_mul _
  have hd2 : HasDerivAt (fun s => k * hadInt (p + 1) w s) (k * (hadInt p w t / t)) t :=
    HasDerivAt.const_mul k (hadInt_succ_hasDerivAt hp hw t ht)
  have hd3 : HasDerivAt (fun s => hadInt (p + α) h s) (hadInt (p + α - 1) h t / t) t :=
    hadInt_order_hasDerivAt hμ hh t ht
  have hw₀d : HasDerivAt w₀
      (c * Real.Gamma γ * t⁻¹ - k * (hadInt p w t / t) + hadInt (p + α - 1) h t / t) t :=
    (hd1.sub hd2).add hd3
  rw [hδeq]
  show t * deriv w₀ t = _
  rw [hw₀d.deriv]
  field_simp

/-- **(D2, generic)** Second Euler derivative of `ᴴI^{2−γ}w` for a shape `w`. -/
lemma eulerδ_eulerδ_hadInt_p_logform {α β k c γ : ℝ} (hγeq : γ = α + 2 * β - α * β) (hγ1 : 1 ≤ γ)
    (hα : 1 < α) (hp : 0 < (2 - α) * (1 - β)) (hκ1 : β * (2 - α) < 1) {w h : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1))) (hh : ContDiffOn ℝ 1 h (Set.Icc 1 (Real.exp 1)))
    (hform : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      w t = c * (Real.log t) ^ (γ - 1) - k * hadInt 1 w t + hadInt α h t) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (eulerδ (hadInt ((2 - α) * (1 - β)) w)) t
        = -k * eulerδ (hadInt ((2 - α) * (1 - β)) w) t
          + eulerδ (hadInt (1 - β * (2 - α)) h) t := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have htne : t ≠ 0 := htpos.ne'
  set p := (2 - α) * (1 - β) with hpdef
  set κ := β * (2 - α) with hκdef
  have hord : p + α - 1 = 1 - κ := by rw [hpdef, hκdef]; ring
  have hK1 : ∀ s ∈ Set.Ioo 1 (Real.exp 1),
      hadInt p w s
        = c * Real.Gamma γ * Real.log s - k * hadInt (p + 1) w s + hadInt (p + α) h s := by
    intro s hs
    have hcongr : hadInt p w s
        = hadInt p (fun x => c * (Real.log x) ^ (γ - 1) - k * hadInt 1 w x + hadInt α h x) s :=
      hadInt_congr_Ioo hs.1.le (fun x hx => hform x ⟨hx.1, lt_of_lt_of_le hx.2 hs.2.le⟩)
    rw [hcongr, hadInt_p_logform hγeq hγ1 hα hp hw hh.continuousOn s hs]
  set w₀ := fun s => c * Real.Gamma γ * Real.log s - k * hadInt (p + 1) w s + hadInt (p + α) h s
    with hw₀def
  have hμ : 1 < p + α := by linarith
  have hd1 : HasDerivAt (fun s => c * Real.Gamma γ * Real.log s) (c * Real.Gamma γ * t⁻¹) t :=
    (Real.hasDerivAt_log htne).const_mul _
  have hd2 : HasDerivAt (fun s => k * hadInt (p + 1) w s) (k * (hadInt p w t / t)) t :=
    HasDerivAt.const_mul k (hadInt_succ_hasDerivAt hp hw t ht)
  have hd3 : HasDerivAt (fun s => hadInt (p + α) h s) (hadInt (p + α - 1) h t / t) t :=
    hadInt_order_hasDerivAt hμ hh.continuousOn t ht
  have hw₀d : HasDerivAt w₀
      (c * Real.Gamma γ * t⁻¹ - k * (hadInt p w t / t) + hadInt (p + α - 1) h t / t) t :=
    (hd1.sub hd2).add hd3
  set e₃ := (rlInt 0 (1 - κ) (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ)
      * Real.exp σ) (Real.log t) + h 1 * (Real.log t) ^ (-κ) / Real.Gamma (1 - κ)) / t with he₃def
  have hDh : HasDerivAt (hadInt (1 - κ) h) e₃ t := hadInt_oneSubκ_hasDerivAt hκ1 hh t ht
  have hD1 : ∀ s ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt p w) s = c * Real.Gamma γ - k * w₀ s + hadInt (1 - κ) h s := by
    intro s hs
    rw [eulerδ_hadInt_p_logform hγeq hγ1 hα hp hw hh.continuousOn hform s hs, hord, hK1 s hs]
  set D1w₀ := fun s => c * Real.Gamma γ - k * w₀ s + hadInt (1 - κ) h s with hD1w₀def
  have hδδ : eulerδ (eulerδ (hadInt p w)) t = eulerδ D1w₀ t := eulerδ_congr_Ioo hD1 t ht
  have hD1w₀d : HasDerivAt D1w₀
      (0 - k * (c * Real.Gamma γ * t⁻¹ - k * (hadInt p w t / t)
        + hadInt (p + α - 1) h t / t) + e₃) t :=
    ((hasDerivAt_const t (c * Real.Gamma γ)).sub (hw₀d.const_mul k)).add hDh
  have he1 : eulerδ (hadInt p w) t
      = t * (c * Real.Gamma γ * t⁻¹ - k * (hadInt p w t / t) + hadInt (p + α - 1) h t / t) := by
    rw [eulerδ_congr_Ioo hK1 t ht]
    show t * deriv w₀ t = _
    rw [hw₀d.deriv]
  have he2 : eulerδ (hadInt (1 - κ) h) t = t * e₃ := by
    show t * deriv (hadInt (1 - κ) h) t = t * e₃
    rw [hDh.deriv]
  rw [hδδ]
  show t * deriv D1w₀ t = _
  rw [hD1w₀d.deriv, he1, he2]
  ring

/-- **(ODE, generic `⟸`)** The sequential equation `seqD w = h` on `Ioo 1 e` for any shape `w`. -/
lemma seqD_eq_of_logform {α β k c γ : ℝ} (hγeq : γ = α + 2 * β - α * β) (hγ1 : 1 ≤ γ)
    (hα : 1 < α) (hp : 0 < (2 - α) * (1 - β)) (hκ0 : 0 < β * (2 - α)) (hκ1 : β * (2 - α) < 1)
    {w h : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1)))
    (hh : ContDiffOn ℝ 1 h (Set.Icc 1 (Real.exp 1)))
    (hform : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      w t = c * (Real.log t) ^ (γ - 1) - k * hadInt 1 w t + hadInt α h t) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), seqD α β k w t = h t := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have ht1 : (1 : ℝ) ≤ t := ht.1.le
  have hτ0 : (0 : ℝ) < Real.log t := Real.log_pos ht.1
  have h1e : (1 : ℝ) ≤ Real.exp 1 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hte : t ≤ Real.exp 1 := ht.2.le
  set p := (2 - α) * (1 - β) with hpdef
  set κ := β * (2 - α) with hκdef
  have hord : p + α - 1 = 1 - κ := by rw [hpdef, hκdef]; ring
  have hD1cont : ContinuousOn (fun s => c * Real.Gamma γ - k * hadInt p w s
      + hadInt (1 - κ) h s) (Set.Icc 1 (Real.exp 1)) :=
    ((continuousOn_const.sub ((hadInt_continuousOn hp h1e hw).const_mul k)).add
      (hadInt_continuousOn (by rw [hκdef]; linarith) h1e hh.continuousOn))
  have hD1 : ∀ s ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt p w) s = c * Real.Gamma γ - k * hadInt p w s + hadInt (1 - κ) h s := by
    intro s hs
    rw [eulerδ_hadInt_p_logform hγeq hγ1 hα hp hw hh.continuousOn hform s hs, hord]
  have hD2 := eulerδ_eulerδ_hadInt_p_logform hγeq hγ1 hα hp hκ1 hw hh hform
  unfold seqD hhD2 hhD1
  rw [hadInt_congr_Ioo ht1 (fun s hs => hD2 s ⟨hs.1, lt_of_lt_of_le hs.2 hte⟩)]
  have hf : IntervalIntegrable (fun σ => (Real.log t - σ) ^ (κ - 1)
      * ((fun s => -k * eulerδ (hadInt p w) s) (Real.exp σ))) volume 0 (Real.log t) := by
    have hmaps : Set.MapsTo Real.exp (Set.Icc 0 (Real.log t)) (Set.Icc 1 (Real.exp 1)) :=
      fun σ hσ => ⟨Real.one_le_exp hσ.1, by
        calc Real.exp σ ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr hσ.2
          _ = t := Real.exp_log htpos
          _ ≤ Real.exp 1 := hte⟩
    have hGcont : ContinuousOn (fun σ => -k * (c * Real.Gamma γ - k * hadInt p w (Real.exp σ)
        + hadInt (1 - κ) h (Real.exp σ))) (Set.Icc 0 (Real.log t)) :=
      (hD1cont.comp Real.continuous_exp.continuousOn hmaps).const_mul (-k)
    have hbase : IntervalIntegrable (fun σ => (Real.log t - σ) ^ (κ - 1)
        * (-k * (c * Real.Gamma γ - k * hadInt p w (Real.exp σ)
          + hadInt (1 - κ) h (Real.exp σ)))) volume 0 (Real.log t) :=
      (rlKernel_intervalIntegrable hκ0).mul_continuousOn (by
        rw [Set.uIcc_of_le hτ0.le]; exact hGcont)
    refine hbase.congr_uIoo ?_
    rw [Set.uIoo_of_le hτ0.le]
    intro σ hσ
    have hσe : Real.exp σ ∈ Set.Ioo 1 (Real.exp 1) :=
      ⟨Real.one_lt_exp_iff.mpr hσ.1,
        Real.exp_lt_exp.mpr (lt_of_lt_of_le hσ.2 (by
          rw [← Real.log_exp 1]; exact Real.log_le_log htpos hte))⟩
    dsimp only
    rw [hD1 (Real.exp σ) hσe]
  have hg : IntervalIntegrable (fun σ => (Real.log t - σ) ^ (κ - 1)
      * ((fun s => eulerδ (hadInt (1 - κ) h) s) (Real.exp σ))) volume 0 (Real.log t) :=
    eulerδ_hadInt_oneSubκ_kernel_integrable hκ0 hκ1 hh ht
  have hsplit : hadInt κ (fun s => -k * eulerδ (hadInt p w) s + eulerδ (hadInt (1 - κ) h) s) t
      = hadInt κ (fun s => -k * eulerδ (hadInt p w) s) t
        + hadInt κ (fun s => eulerδ (hadInt (1 - κ) h) s) t := hadInt_add_of_int ht1 hf hg
  rw [hsplit, hadInt_const_mul (-k) (fun s => eulerδ (hadInt p w) s) ht1,
      hadInt_eulerδ_inv hκ0 hκ1 hh t ht]
  ring

namespace BVPData
variable (P : BVPData)

/-- **(ODE `⟸`, component 1)** `seqD α₁ β₁ k₁ u = h₁` on `Ioo 1 e` when `u = Φ₁`.
Instance of the generic `seqD_eq_of_logform`: `Φ₁` is the shape with `c = (X₁+A·X₂)/Δ`, `γ = γ₁`. -/
lemma seqD_Φ₁_eq (hp : 0 < (2 - P.α₁) * (1 - P.β₁)) (hκ0 : 0 < P.β₁ * (2 - P.α₁))
    (hκ1 : P.β₁ * (2 - P.α₁) < 1) {u v h₁ h₂ : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hh₁ : ContDiffOn ℝ 1 h₁ (Set.Icc 1 (Real.exp 1)))
    (hfix : ∀ x ∈ Set.Icc 1 (Real.exp 1), u x = P.Φ₁ u v h₁ h₂ x) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), seqD P.α₁ P.β₁ P.k₁ u t = h₁ t := by
  refine seqD_eq_of_logform (c := (P.X₁ u v h₁ h₂ + P.A * P.X₂ u v h₁ h₂) / P.Δ)
    (rfl : P.γ₁ = P.α₁ + 2 * P.β₁ - P.α₁ * P.β₁) P.one_le_γ₁ P.hα₁.1 hp hκ0 hκ1 hu hh₁ ?_
  intro t ht
  rw [hfix t ⟨ht.1.le, ht.2.le⟩]
  unfold BVPData.Φ₁
  ring

/-- **(ODE `⟸`, component 2)** `seqD α₂ β₂ k₂ v = h₂` on `Ioo 1 e` when `v = Φ₂`.
Instance of the generic `seqD_eq_of_logform`: `Φ₂` is the shape with `c = (X₂+B·X₁)/Δ`, `γ = γ₂`. -/
lemma seqD_Φ₂_eq (hp : 0 < (2 - P.α₂) * (1 - P.β₂)) (hκ0 : 0 < P.β₂ * (2 - P.α₂))
    (hκ1 : P.β₂ * (2 - P.α₂) < 1) {u v h₁ h₂ : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc 1 (Real.exp 1)))
    (hh₂ : ContDiffOn ℝ 1 h₂ (Set.Icc 1 (Real.exp 1)))
    (hfix : ∀ x ∈ Set.Icc 1 (Real.exp 1), v x = P.Φ₂ u v h₁ h₂ x) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), seqD P.α₂ P.β₂ P.k₂ v t = h₂ t := by
  refine seqD_eq_of_logform (c := (P.X₂ u v h₁ h₂ + P.B * P.X₁ u v h₁ h₂) / P.Δ)
    (rfl : P.γ₂ = P.α₂ + 2 * P.β₂ - P.α₂ * P.β₂) P.one_le_γ₂ P.hα₂.1 hp hκ0 hκ1 hv hh₂ ?_
  intro t ht
  rw [hfix t ⟨ht.1.le, ht.2.le⟩]
  unfold BVPData.Φ₂
  ring

end BVPData
end HadamardFc
