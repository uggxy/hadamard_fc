import HadamardFc.RLSemigroup

/-!
# Integrable-function semigroup `I^α (I¹ f) = I^{α+1} f` (Phase 5.2)

The semigroup `rlInt_semigroup` assumes the integrand is continuous. For the Hilfer–Hadamard
inversion of an **absolutely continuous** solution, the derivative `f = G'` is only integrable
(singular at the base point), so we need a version with an integrability hypothesis.

We prove it for **inner order `1`** (`I^α (I¹ f) = I^{α+1} f`), which is exactly the instance the
inversion needs (`I^{1-κ}(I¹ G') = I^{2-κ} G'`). With inner order `1` the inner kernel
`(s-r)^{1-1} = 1` is **non-singular**, so the triangular kernel is the separable product
`(t-s)^{α-1} · f(r)` on `{r ≤ s}`, and its product-integrability follows from `Integrable.mul_prod`
(an `L¹ ⊗ L¹` fact) rather than the continuity bound of the general case.

* `rlInt_swap_of_integrable` — the Fubini swap, taking product-integrability of the triangular
  kernel as a hypothesis (the swap's inner-integral steps never use continuity).
* `sgKer_one_integrable`      — product-integrability of the `β = 1` kernel for integrable `f`.
* `rlInt_one_semigroup_int`   — `I^α (I¹ f) = I^{α+1} f` for `f` interval-integrable.

For the inversion of an **absolutely continuous** solution we also need the *complementary*
instance with **outer order `1`** (`I¹ (I^β f) = I^{1+β} f`), where now the outer kernel
`(t-s)^{1-1} = 1` is non-singular but the inner kernel `(s-r)^{β-1}` is singular. Here the kernel is
`(s-r)^{β-1} f(r)`, not a separable product, so `Integrable.mul_prod` no longer applies; instead we
use `integrable_prod_iff'` (integrate the `s`-variable first — the singular inner kernel integrates
to the finite `(t-r)^β/β`), dominated by `(t-a)^β/β · |f(r)|` with `f` integrable.

* `leftKernel_intervalIntegrable` — `(s-r)^{β-1}` is interval-integrable on `[r,t]` (`0 < β`).
* `integral_leftKernel`           — `∫_r^t (s-r)^{β-1} ds = (t-r)^β/β`.
* `sgKer_outerOne_integrable`     — product-integrability of the `α = 1` kernel for integrable `f`.
* `rlInt_one_semigroup_int'`      — `I¹ (I^β f) = I^{1+β} f` for `f` interval-integrable.
-/

namespace HadamardFc

open scoped Real
open intervalIntegral MeasureTheory Set

/-- The Fubini swap of the iterated RL integral, with product-integrability of the triangular
kernel supplied as a hypothesis. The inner-integral evaluations use only the kernel's definition and
measure manipulations — no continuity — so this serves both the continuous and the integrable cases. -/
lemma rlInt_swap_of_integrable {a t α β : ℝ} (hat : a ≤ t) {f : ℝ → ℝ}
    (hint : Integrable (Function.uncurry (sgKer t α β f))
      ((volume.restrict (Ioc a t)).prod (volume.restrict (Ioc a t)))) :
    (∫ s in a..t, (t - s) ^ (α - 1) * ∫ r in a..s, (s - r) ^ (β - 1) * f r)
      = ∫ r in a..t, (∫ s in r..t, (t - s) ^ (α - 1) * (s - r) ^ (β - 1)) * f r := by
  set μ : Measure ℝ := volume.restrict (Ioc a t) with hμ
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

/-- Product-integrability of the `β = 1` triangular kernel for an interval-integrable `f`.
With inner order `1` the kernel is the separable product `(t-s)^{α-1} · f(r)` on `{r ≤ s}`, so
integrability is an `L¹ ⊗ L¹` fact (`Integrable.mul_prod`) restricted to the (measurable) triangle. -/
lemma sgKer_one_integrable {a t α : ℝ} (hα : 0 < α) (hat : a ≤ t) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a t) :
    Integrable (Function.uncurry (sgKer t α 1 f))
      ((volume.restrict (Ioc a t)).prod (volume.restrict (Ioc a t))) := by
  set μ : Measure ℝ := volume.restrict (Ioc a t) with hμ
  have hF : Integrable (fun s => (t - s) ^ (α - 1)) μ := by
    rw [hμ]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp (rlKernel_intervalIntegrable hα)
  have hG : Integrable f μ := by
    rw [hμ]; exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hf
  have hbase : Integrable (fun p : ℝ × ℝ => (t - p.1) ^ (α - 1) * f p.2) (μ.prod μ) :=
    hF.mul_prod hG
  have hbaseq : (fun p : ℝ × ℝ => (t - p.1) ^ (α - 1) * ((p.1 - p.2) ^ ((1:ℝ) - 1) * f p.2))
      = (fun p : ℝ × ℝ => (t - p.1) ^ (α - 1) * f p.2) := by
    funext p; rw [show (1:ℝ) - 1 = 0 by ring, Real.rpow_zero, one_mul]
  rw [uncurry_sgKer_eq, hbaseq]
  exact hbase.indicator (measurableSet_le measurable_snd measurable_fst)

/-- **Integrable-function semigroup (inner order 1).** For `α > 0` and `f` interval-integrable on
`[a,t]`, `I^α_a (I¹_a f) = I^{α+1}_a f`. The `L¹` analogue of `rlInt_semigroup` at `β = 1`. -/
theorem rlInt_one_semigroup_int {a t α : ℝ} (hα : 0 < α) (hat : a ≤ t) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a t) :
    rlInt a α (rlInt a 1 f) t = rlInt a (α + 1) f t := by
  have hβ : (0:ℝ) < 1 := one_pos
  have hint := sgKer_one_integrable hα hat hf
  have hΓα : Real.Gamma α ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hα)
  have hΓαβ : Real.Gamma (α + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have e1 : (∫ s in a..t, (t - s) ^ (α - 1) * rlInt a 1 f s)
      = (Real.Gamma 1)⁻¹ * ∫ s in a..t, (t - s) ^ (α - 1)
          * ∫ r in a..s, (s - r) ^ ((1:ℝ) - 1) * f r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [rlInt]; ring
  have e2 : (∫ r in a..t, (∫ s in r..t, (t - s) ^ (α - 1) * (s - r) ^ ((1:ℝ) - 1)) * f r)
      = (Real.Gamma α * Real.Gamma 1 / Real.Gamma (α + 1))
        * ∫ r in a..t, (t - r) ^ (α + 1 - 1) * f r := by
    rw [← intervalIntegral.integral_const_mul, integral_of_le hat, integral_of_le hat]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hnt : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t := by rw [ae_iff]; simp
    filter_upwards [hnt] with r hrne hrmem
    have hrt' : r < t := lt_of_le_of_ne hrmem.2 hrne
    rw [kernel_s_integral hα hβ hrt']; ring
  have key : rlInt a α (rlInt a 1 f) t
      = (Real.Gamma α)⁻¹ * (Real.Gamma 1)⁻¹
        * (Real.Gamma α * Real.Gamma 1 / Real.Gamma (α + 1))
        * ∫ r in a..t, (t - r) ^ (α + 1 - 1) * f r := by
    rw [rlInt, e1, rlInt_swap_of_integrable hat hint, e2]; ring
  rw [key, rlInt]
  congr 1
  field_simp

/-! ### Complementary instance: outer order `1`, singular inner kernel -/

/-- The left kernel `s ↦ (s - r) ^ (β - 1)` is interval-integrable on `[r, t]` for `0 < β`.
The singularity at `s = r` (when `β < 1`) is integrable because `β - 1 > -1`. The mirror of
`rlKernel_intervalIntegrable`, obtained from `intervalIntegrable_rpow'` by the shift `x ↦ x - r`. -/
lemma leftKernel_intervalIntegrable {r t β : ℝ} (hβ : 0 < β) :
    IntervalIntegrable (fun s => (s - r) ^ (β - 1)) volume r t := by
  have h : -1 < β - 1 := by linarith
  have := (intervalIntegrable_rpow' (a := 0) (b := t - r) h).comp_sub_right r
  simpa using this

/-- `∫_r^t (s - r) ^ (β - 1) ds = (t - r) ^ β / β` for `0 < β` (the mirror of `integral_rlKernel`). -/
lemma integral_leftKernel {r t β : ℝ} (hβ : 0 < β) :
    ∫ s in r..t, (s - r) ^ (β - 1) = (t - r) ^ β / β := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ (β - 1)) r, sub_self,
      integral_rpow (Or.inl (show (-1 : ℝ) < β - 1 by linarith)),
      show β - 1 + 1 = β by ring, Real.zero_rpow (ne_of_gt hβ), sub_zero]

/-- Product-integrability of the `α = 1` triangular kernel for an interval-integrable `f`.
With outer order `1` the kernel is `(s-r)^{β-1} · f(r)` on `{r ≤ s}` — singular in `(s-r)` but *not*
a separable product, so we integrate the `s`-variable first (`integrable_prod_iff'`): the singular
inner kernel integrates to the finite `(t-r)^β/β`, dominated by `(t-a)^β/β · |f(r)|`. -/
lemma sgKer_outerOne_integrable {a t β : ℝ} (hβ : 0 < β) (hat : a ≤ t) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a t) :
    Integrable (Function.uncurry (sgKer t 1 β f))
      ((volume.restrict (Ioc a t)).prod (volume.restrict (Ioc a t))) := by
  set μ : Measure ℝ := volume.restrict (Ioc a t) with hμ
  have hf_aesm : AEStronglyMeasurable f μ := by
    rw [hμ]; exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hf).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (Function.uncurry (sgKer t 1 β f)) (μ.prod μ) := by
    rw [uncurry_sgKer_eq]
    refine AEStronglyMeasurable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
    refine (((measurable_const.sub measurable_fst).pow_const ((1:ℝ) - 1)).aestronglyMeasurable).mul ?_
    exact (((measurable_fst.sub measurable_snd).pow_const (β - 1)).aestronglyMeasurable).mul
      hf_aesm.comp_snd
  rw [integrable_prod_iff' hmeas]
  refine ⟨?_, ?_⟩
  · -- slice integrability: for a.e. r, s ↦ sgKer .. s r is integrable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrt : r ≤ t := hr.2
    have hsub : Icc r t ⊆ Ioc a t := fun x hx => ⟨lt_of_lt_of_le hr.1 hx.1, hx.2⟩
    have hslice : (fun s => Function.uncurry (sgKer t 1 β f) (s, r))
        =ᵐ[μ] (Icc r t).indicator (fun s => (t - s) ^ ((1:ℝ) - 1) * ((s - r) ^ (β - 1) * f r)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [Function.uncurry, sgKer, Set.indicator_apply, Set.mem_Icc]
      by_cases h : r ≤ s
      · simp [h, hs.2]
      · simp [h]
    rw [integrable_congr hslice, integrable_indicator_iff measurableSet_Icc]
    show Integrable _ (μ.restrict (Icc r t))
    rw [hμ, Measure.restrict_restrict_of_subset hsub]
    have he : (fun s => (t - s) ^ ((1:ℝ) - 1) * ((s - r) ^ (β - 1) * f r))
        = (fun s => (s - r) ^ (β - 1) * f r) := by
      funext s; rw [show (1:ℝ) - 1 = 0 by ring, Real.rpow_zero, one_mul]
    rw [he]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hrt).mp
      (leftKernel_intervalIntegrable hβ)).mul_const (f r)
  · -- the norm-integral in s is integrable, dominated by `(t-a)^β/β · |f r|`
    have habs : Integrable (fun r => |f r|) μ := by
      rw [hμ]; exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hf).abs
    refine (habs.const_mul ((t - a) ^ β / β)).mono' ?_ ?_
    · exact hmeas.norm.prod_swap.integral_prod_right'
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have har : a ≤ r := le_of_lt hr.1
      have hrt : r ≤ t := hr.2
      have hsub : Icc r t ⊆ Ioc a t := fun x hx => ⟨lt_of_lt_of_le hr.1 hx.1, hx.2⟩
      have hnormeq : (fun s => ‖Function.uncurry (sgKer t 1 β f) (s, r)‖)
          =ᵐ[μ] (Icc r t).indicator
            (fun s => (t - s) ^ ((1:ℝ) - 1) * ((s - r) ^ (β - 1) * |f r|)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hst : s ≤ t := hs.2
        simp only [Function.uncurry, sgKer, Set.indicator_apply, Set.mem_Icc, Real.norm_eq_abs]
        by_cases h : r ≤ s
        · rw [if_pos h, if_pos ⟨h, hst⟩, abs_mul, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ t - s) _),
            abs_of_nonneg (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ s - r) _)]
        · rw [if_neg h, if_neg (fun hc => h hc.1), abs_zero]
      have hval : (∫ s, ‖Function.uncurry (sgKer t 1 β f) (s, r)‖ ∂μ)
          = ∫ s in r..t, (t - s) ^ ((1:ℝ) - 1) * ((s - r) ^ (β - 1) * |f r|) := by
        rw [integral_congr_ae hnormeq, MeasureTheory.integral_indicator measurableSet_Icc,
            hμ, Measure.restrict_restrict_of_subset hsub, integral_Icc_eq_integral_Ioc,
            ← integral_of_le hrt]
      have hInnerEq : (∫ s in r..t, (t - s) ^ ((1:ℝ) - 1) * ((s - r) ^ (β - 1) * |f r|))
          = |f r| * ((t - r) ^ β / β) := by
        have he : (fun s => (t - s) ^ ((1:ℝ) - 1) * ((s - r) ^ (β - 1) * |f r|))
            = (fun s => |f r| * (s - r) ^ (β - 1)) := by
          funext s; rw [show (1:ℝ) - 1 = 0 by ring, Real.rpow_zero, one_mul]; ring
        rw [he, intervalIntegral.integral_const_mul, integral_leftKernel hβ]
      rw [Real.norm_eq_abs, hval, hInnerEq]
      have hnn : 0 ≤ |f r| * ((t - r) ^ β / β) :=
        mul_nonneg (abs_nonneg _) (div_nonneg (Real.rpow_nonneg (by linarith) _) hβ.le)
      rw [abs_of_nonneg hnn]
      have hle : (t - r) ^ β / β ≤ (t - a) ^ β / β := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by linarith) (by linarith) hβ.le) (inv_nonneg.mpr hβ.le)
      calc |f r| * ((t - r) ^ β / β)
          ≤ |f r| * ((t - a) ^ β / β) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
        _ = (t - a) ^ β / β * |f r| := by ring

/-- **Integrable-function semigroup (outer order 1).** For `β > 0` and `f` interval-integrable on
`[a,t]`, `I¹_a (I^β_a f) = I^{1+β}_a f`. The `L¹` analogue of `rlInt_semigroup` at `α = 1`; the
complement of `rlInt_one_semigroup_int`, used for `I¹(I^{1-κ}G') = I^{2-κ}G'`. -/
theorem rlInt_one_semigroup_int' {a t β : ℝ} (hβ : 0 < β) (hat : a ≤ t) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a t) :
    rlInt a 1 (rlInt a β f) t = rlInt a (1 + β) f t := by
  have hα : (0:ℝ) < 1 := one_pos
  have hint := sgKer_outerOne_integrable hβ hat hf
  have hΓβ : Real.Gamma β ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hβ)
  have hΓαβ : Real.Gamma (1 + β) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have e1 : (∫ s in a..t, (t - s) ^ ((1:ℝ) - 1) * rlInt a β f s)
      = (Real.Gamma β)⁻¹ * ∫ s in a..t, (t - s) ^ ((1:ℝ) - 1)
          * ∫ r in a..s, (s - r) ^ (β - 1) * f r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [rlInt]; ring
  have e2 : (∫ r in a..t, (∫ s in r..t, (t - s) ^ ((1:ℝ) - 1) * (s - r) ^ (β - 1)) * f r)
      = (Real.Gamma 1 * Real.Gamma β / Real.Gamma (1 + β))
        * ∫ r in a..t, (t - r) ^ (1 + β - 1) * f r := by
    rw [← intervalIntegral.integral_const_mul, integral_of_le hat, integral_of_le hat]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hnt : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t := by rw [ae_iff]; simp
    filter_upwards [hnt] with r hrne hrmem
    have hrt' : r < t := lt_of_le_of_ne hrmem.2 hrne
    rw [kernel_s_integral hα hβ hrt']; ring
  have key : rlInt a 1 (rlInt a β f) t
      = (Real.Gamma 1)⁻¹ * (Real.Gamma β)⁻¹
        * (Real.Gamma 1 * Real.Gamma β / Real.Gamma (1 + β))
        * ∫ r in a..t, (t - r) ^ (1 + β - 1) * f r := by
    rw [rlInt, e1, rlInt_swap_of_integrable hat hint, e2]; ring
  rw [key, rlInt]
  congr 1
  field_simp

end HadamardFc
