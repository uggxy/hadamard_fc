import HadamardFc.RLPower
import HadamardFc.RLBound
import HadamardFc.RLCont
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Semigroup property of the Riemann–Liouville integral (Lemma 1.8)

`rlInt a α (rlInt a β f) t = rlInt a (α+β) f t` for `α, β > 0` and `f` continuous on `[a,t]`.

Strategy (classical): unfold the two integrals, swap the order of the `s`- and `r`-integrations
over the triangle `a ≤ r ≤ s ≤ t` (Fubini), compute the resulting inner `s`-integral in closed form
(this is exactly `rlInt_rpow` based at `r`), then collect the `Γ` factors.

The transfer to the Hadamard integral (Lemma 2.7) is in `HadBasic`/a sibling file via
`hadInt_eq_rlInt`.
-/

namespace HadamardFc

open scoped Real
open intervalIntegral MeasureTheory Set

/-- The triangular kernel for the semigroup Fubini swap:
`sgKer t α β f s r = (t-s)^(α-1) (s-r)^(β-1) f r` on the triangle `r ≤ s`, else `0`. -/
noncomputable def sgKer (t α β : ℝ) (f : ℝ → ℝ) (s r : ℝ) : ℝ :=
  if r ≤ s then (t - s) ^ (α - 1) * ((s - r) ^ (β - 1) * f r) else 0

/-- The inner `s`-integral of the semigroup computation, in closed form.
`∫_r^t (t-s)^(α-1) (s-r)^(β-1) ds = Γ(α) Γ(β) / Γ(α+β) · (t-r)^(α+β-1)` for `r < t`.
Derived from the power rule `rlInt_rpow` (which is this integral scaled by `Γ(α)⁻¹`). -/
lemma kernel_s_integral {r t α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hrt : r < t) :
    (∫ s in r..t, (t - s) ^ (α - 1) * (s - r) ^ (β - 1))
      = Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) * (t - r) ^ (α + β - 1) := by
  have hpow := rlInt_rpow (a := r) (t := t) hα hβ hrt
  rw [rlInt] at hpow
  -- hpow : Γ(α)⁻¹ * ∫ s in r..t, (t-s)^(α-1) * (s-r)^(β-1)
  --        = Γ(β) / Γ(α+β) * (t-r)^(α+β-1)
  have hΓα : Real.Gamma α ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hα)
  field_simp at hpow ⊢
  linarith [hpow]

/-- The uncurried triangular kernel, as an indicator of the measurable triangle `{p | p.2 ≤ p.1}`
of the product-measurable base function. -/
lemma uncurry_sgKer_eq (t α β : ℝ) (f : ℝ → ℝ) :
    Function.uncurry (sgKer t α β f)
      = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator
          (fun p => (t - p.1) ^ (α - 1) * ((p.1 - p.2) ^ (β - 1) * f p.2)) := by
  funext p
  simp only [Function.uncurry, sgKer, Set.indicator_apply, Set.mem_setOf_eq]

/-- Product-integrability of the triangular kernel over `Ioc a t × Ioc a t`. -/
lemma sgKer_integrable {a t α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hat : a ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a t)) :
    Integrable (Function.uncurry (sgKer t α β f))
      ((volume.restrict (Ioc a t)).prod (volume.restrict (Ioc a t))) := by
  set μ : Measure ℝ := volume.restrict (Ioc a t) with hμ
  -- bound on |f|
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := t)).exists_bound_of_continuousOn hf
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM a ⟨le_refl a, hat⟩)
  -- a.e.-strong measurability of f on Ioc a t
  have hf_aesm : AEStronglyMeasurable f μ :=
    (hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  -- a.e.-strong measurability of the uncurried kernel on the product
  have hmeas : AEStronglyMeasurable (Function.uncurry (sgKer t α β f)) (μ.prod μ) := by
    rw [uncurry_sgKer_eq]
    refine AEStronglyMeasurable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
    refine (((measurable_const.sub measurable_fst).pow_const (α - 1)).aestronglyMeasurable).mul ?_
    exact (((measurable_fst.sub measurable_snd).pow_const (β - 1)).aestronglyMeasurable).mul
      hf_aesm.comp_snd
  rw [integrable_prod_iff hmeas]
  refine ⟨?_, ?_⟩
  · -- slice integrability: for a.e. s, r ↦ sgKer .. s r is integrable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have has : a ≤ s := le_of_lt hs.1
    have hst : s ≤ t := hs.2
    -- the slice agrees a.e.[μ] with the `Ioc a s`-indicator of the RL integrand
    have hslice : (fun r => Function.uncurry (sgKer t α β f) (s, r))
        =ᵐ[μ] (Ioc a s).indicator (fun r => (t - s) ^ (α - 1) * ((s - r) ^ (β - 1) * f r)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      simp only [Function.uncurry, sgKer, Set.indicator_apply, Set.mem_Ioc]
      by_cases h : r ≤ s
      · simp [h, hr.1]
      · simp [h]
    rw [integrable_congr hslice, integrable_indicator_iff measurableSet_Ioc]
    -- IntegrableOn over Ioc a s: it is the RL integrand (× constant) on [a,s]
    have hcont : ContinuousOn f (Set.Icc a s) := hf.mono (Icc_subset_Icc le_rfl hst)
    have hii : IntervalIntegrable (fun r => (s - r) ^ (β - 1) * f r) volume a s :=
      rlIntegrand_intervalIntegrable hβ has hcont
    have hvol : IntegrableOn (fun r => (s - r) ^ (β - 1) * f r) (Ioc a s) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le has).mp hii
    show Integrable _ (μ.restrict (Ioc a s))
    rw [hμ, Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hst)]
    exact hvol.const_mul _
  · -- the norm-integral in s is integrable, dominated by `C · (t-s)^(α-1)`
    have hdom : Integrable
        (fun s => M * (t - a) ^ β / β * (t - s) ^ (α - 1)) μ := by
      have hk : IntervalIntegrable (fun s => (t - s) ^ (α - 1)) volume a t :=
        rlKernel_intervalIntegrable hα
      have : IntegrableOn (fun s => (t - s) ^ (α - 1)) (Ioc a t) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hk
      exact (this.const_mul _)
    refine hdom.mono' ?_ ?_
    · exact hmeas.norm.integral_prod_right'
    · -- pointwise bound on the slice norm-integral
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have has : a ≤ s := le_of_lt hs.1
      have hst : s ≤ t := hs.2
      have hnn : (0:ℝ) ≤ (t - s) ^ (α - 1) := Real.rpow_nonneg (by linarith) _
      -- the slice norm agrees a.e.[μ] with the `Ioc a s`-indicator of the nonnegative integrand
      have hnormeq : (fun r => ‖Function.uncurry (sgKer t α β f) (s, r)‖)
          =ᵐ[μ] (Ioc a s).indicator (fun r => (t - s) ^ (α - 1) * ((s - r) ^ (β - 1) * |f r|)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        simp only [Function.uncurry, sgKer, Set.indicator_apply, Set.mem_Ioc, Real.norm_eq_abs]
        by_cases h : r ≤ s
        · rw [if_pos h, if_pos ⟨hr.1, h⟩, abs_mul, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ t - s) _),
            abs_of_nonneg (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ s - r) _)]
        · rw [if_neg h, if_neg (fun hc => h hc.2), abs_zero]
      -- evaluate the norm-integral as an interval integral over [a,s]
      have hval : (∫ r, ‖Function.uncurry (sgKer t α β f) (s, r)‖ ∂μ)
          = ∫ r in a..s, (t - s) ^ (α - 1) * ((s - r) ^ (β - 1) * |f r|) := by
        rw [integral_congr_ae hnormeq, MeasureTheory.integral_indicator measurableSet_Ioc,
            hμ, Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hst),
            ← integral_of_le has]
      rw [Real.norm_eq_abs, hval]
      -- the interval integrand is nonnegative, so drop the absolute value
      have hInn : 0 ≤ ∫ r in a..s, (t - s) ^ (α - 1) * ((s - r) ^ (β - 1) * |f r|) := by
        apply intervalIntegral.integral_nonneg has
        intro r hr
        exact mul_nonneg hnn (mul_nonneg (Real.rpow_nonneg (by linarith [hr.2] : (0:ℝ) ≤ s - r) _)
          (abs_nonneg _))
      rw [abs_of_nonneg hInn]
      -- pull out the constant and bound |f| ≤ M
      have hcontI : ContinuousOn f (Set.Icc a s) := hf.mono (Icc_subset_Icc le_rfl hst)
      have hiiM : IntervalIntegrable (fun r => (s - r) ^ (β - 1) * M) volume a s :=
        (rlKernel_intervalIntegrable hβ).mul_const M
      have hiif : IntervalIntegrable (fun r => (s - r) ^ (β - 1) * |f r|) volume a s :=
        rlIntegrand_intervalIntegrable (a := a) (t := s) hβ has hcontI.abs
      calc ∫ r in a..s, (t - s) ^ (α - 1) * ((s - r) ^ (β - 1) * |f r|)
          = (t - s) ^ (α - 1) * ∫ r in a..s, (s - r) ^ (β - 1) * |f r| := by
            rw [intervalIntegral.integral_const_mul]
        _ ≤ (t - s) ^ (α - 1) * ∫ r in a..s, (s - r) ^ (β - 1) * M := by
            refine mul_le_mul_of_nonneg_left ?_ hnn
            refine intervalIntegral.integral_mono_on has hiif hiiM (fun r hr => ?_)
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith [hr.2] : (0:ℝ) ≤ s - r) _)
            rw [← Real.norm_eq_abs]; exact hM r ⟨hr.1, le_trans hr.2 hst⟩
        _ = (t - s) ^ (α - 1) * (M * ((s - a) ^ β / β)) := by
            rw [intervalIntegral.integral_mul_const, integral_rlKernel hβ]; ring
        _ ≤ M * (t - a) ^ β / β * (t - s) ^ (α - 1) := by
            have hsa : (s - a) ^ β ≤ (t - a) ^ β :=
              Real.rpow_le_rpow (by linarith) (by linarith) hβ.le
            have hdiv : (s - a) ^ β / β ≤ (t - a) ^ β / β := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right hsa (inv_nonneg.mpr hβ.le)
            have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv hM0) hnn
            calc (t - s) ^ (α - 1) * (M * ((s - a) ^ β / β))
                ≤ (t - s) ^ (α - 1) * (M * ((t - a) ^ β / β)) := h2
              _ = M * (t - a) ^ β / β * (t - s) ^ (α - 1) := by ring

/-- Fubini swap of the iterated RL integral over the triangle `a ≤ r ≤ s ≤ t`. -/
lemma rlInt_swap {a t α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hat : a ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a t)) :
    (∫ s in a..t, (t - s) ^ (α - 1) * ∫ r in a..s, (s - r) ^ (β - 1) * f r)
      = ∫ r in a..t, (∫ s in r..t, (t - s) ^ (α - 1) * (s - r) ^ (β - 1)) * f r := by
  set μ : Measure ℝ := volume.restrict (Ioc a t) with hμ
  have hint := sgKer_integrable hα hβ hat hf
  -- inner `r`-integral, for `s ∈ Ioc a t`
  have hInnerR : ∀ s ∈ Ioc a t, (∫ r, sgKer t α β f s r ∂μ)
      = (t - s) ^ (α - 1) * ∫ r in a..s, (s - r) ^ (β - 1) * f r := by
    intro s hs
    have has : a ≤ s := hs.1.le
    have hst : s ≤ t := hs.2
    have heq : (fun r => sgKer t α β f s r)
        =ᵐ[μ] (Ioc a s).indicator (fun r => (t - s) ^ (α - 1) * ((s - r) ^ (β - 1) * f r)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      simp only [sgKer, Set.indicator_apply, Set.mem_Ioc]
      by_cases h : r ≤ s
      · simp [h, hr.1]
      · simp [h]
    rw [integral_congr_ae heq, MeasureTheory.integral_indicator measurableSet_Ioc, hμ,
        Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hst), ← integral_of_le has,
        intervalIntegral.integral_const_mul]
  -- inner `s`-integral, for `r ∈ Ioc a t`
  have hInnerS : ∀ r ∈ Ioc a t, (∫ s, sgKer t α β f s r ∂μ)
      = (∫ s in r..t, (t - s) ^ (α - 1) * (s - r) ^ (β - 1)) * f r := by
    intro r hr
    have har : a ≤ r := hr.1.le
    have hrt : r ≤ t := hr.2
    have hsub : Icc r t ⊆ Ioc a t := fun x hx => ⟨lt_of_lt_of_le hr.1 hx.1, hx.2⟩
    have heq : (fun s => sgKer t α β f s r)
        =ᵐ[μ] (Icc r t).indicator (fun s => (t - s) ^ (α - 1) * ((s - r) ^ (β - 1) * f r)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [sgKer, Set.indicator_apply, Set.mem_Icc]
      by_cases h : r ≤ s
      · simp [h, hs.2]
      · simp [h]
    have hfun : (fun s => (t - s) ^ (α - 1) * ((s - r) ^ (β - 1) * f r))
        = fun s => ((t - s) ^ (α - 1) * (s - r) ^ (β - 1)) * f r := by funext s; ring
    rw [integral_congr_ae heq, MeasureTheory.integral_indicator measurableSet_Icc, hμ,
        Measure.restrict_restrict_of_subset hsub, integral_Icc_eq_integral_Ioc,
        ← integral_of_le hrt, hfun, intervalIntegral.integral_mul_const]
  -- assemble via the Fubini swap
  calc (∫ s in a..t, (t - s) ^ (α - 1) * ∫ r in a..s, (s - r) ^ (β - 1) * f r)
      = ∫ s, (∫ r, sgKer t α β f s r ∂μ) ∂μ := by
        rw [hμ, integral_of_le hat]
        refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun s hs => ?_)
        exact (hInnerR s hs).symm
    _ = ∫ r, (∫ s, sgKer t α β f s r ∂μ) ∂μ := integral_integral_swap hint
    _ = ∫ r in a..t, (∫ s in r..t, (t - s) ^ (α - 1) * (s - r) ^ (β - 1)) * f r := by
        rw [hμ, integral_of_le hat]
        refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun r hr => ?_)
        exact hInnerS r hr

/-- **Lemma 1.8 (semigroup property).** For `α, β > 0` and `f` continuous on `[a,t]`,
`I^α_a (I^β_a f) = I^{α+β}_a f`. -/
theorem rlInt_semigroup {a t α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hat : a ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a t)) :
    rlInt a α (rlInt a β f) t = rlInt a (α + β) f t := by
  have hΓα : Real.Gamma α ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hα)
  have hΓβ : Real.Gamma β ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hβ)
  have hΓαβ : Real.Gamma (α + β) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  -- pull the constant `Γ(β)⁻¹` out of the outer integral
  have e1 : (∫ s in a..t, (t - s) ^ (α - 1) * rlInt a β f s)
      = (Real.Gamma β)⁻¹ * ∫ s in a..t, (t - s) ^ (α - 1) * ∫ r in a..s, (s - r) ^ (β - 1) * f r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [rlInt]; ring
  -- evaluate the inner `s`-integral via the closed form `kernel_s_integral` (a.e. in `r`)
  have e2 : (∫ r in a..t, (∫ s in r..t, (t - s) ^ (α - 1) * (s - r) ^ (β - 1)) * f r)
      = (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β))
        * ∫ r in a..t, (t - r) ^ (α + β - 1) * f r := by
    rw [← intervalIntegral.integral_const_mul, integral_of_le hat, integral_of_le hat]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hnt : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t := by
      rw [ae_iff]; simp [Real.volume_singleton]
    filter_upwards [hnt] with r hrne hrmem
    have hrt' : r < t := lt_of_le_of_ne hrmem.2 hrne
    rw [kernel_s_integral hα hβ hrt']; ring
  -- assemble
  have key : rlInt a α (rlInt a β f) t
      = (Real.Gamma α)⁻¹ * (Real.Gamma β)⁻¹ * (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β))
        * ∫ r in a..t, (t - r) ^ (α + β - 1) * f r := by
    rw [rlInt, e1, rlInt_swap hα hβ hat hf, e2]; ring
  rw [key, rlInt]
  congr 1
  field_simp

end HadamardFc
