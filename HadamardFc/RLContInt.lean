import HadamardFc.RLCont
import Mathlib.Analysis.Convolution

/-!
# Continuity of the RL integral of a singular-but-integrable function (AC support)

`rlInt_continuousOn` needs `sup |f| < ∞`. For the `⟸`/non-vacuity direction the forcing's derivative
`G'` is only continuous on the half-open `Ioc 0 T` (singular at `0`) and merely `L¹` on `[0,T]`.
`rlInt_continuousAt_Ioo_of_int` shows `rlInt 0 β G'` is still continuous at each interior point `σ₀`,
by splitting `∫₀^σ = ∫₀^δ + ∫_δ^σ` at `δ = σ₀/2`: the far part `∫_δ^σ` is an ordinary `rlInt δ β`
of the continuous `G'|[δ,T]`; the near part `∫₀^δ` has a *bounded* kernel (no singularity, since
`ρ ≤ δ < σ`) and is continuous by dominated convergence (`continuousAt_of_dominated_interval`).
-/

namespace HadamardFc

open scoped Real
open intervalIntegral MeasureTheory Set

set_option maxHeartbeats 1000000 in
/-- Continuity of `rlInt 0 β G'` at an interior point, for `G'` continuous on `Ioc 0 T` and
integrable on `[0,T]` (`β > 0`). -/
lemma rlInt_continuousAt_Ioo_of_int {β T : ℝ} (hβ : 0 < β) {G' : ℝ → ℝ}
    (hcont : ContinuousOn G' (Set.Ioc 0 T)) (hint : IntervalIntegrable G' volume 0 T)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Set.Ioo 0 T) :
    ContinuousAt (rlInt 0 β G') σ₀ := by
  obtain ⟨hσ₀0, hσ₀T⟩ := hσ₀
  set δ := σ₀ / 2 with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; linarith
  have hδσ₀ : δ < σ₀ := by rw [hδdef]; linarith
  have hδT : δ < T := lt_trans hδσ₀ hσ₀T
  -- open neighbourhood `U = (3δ/2, T)` of `σ₀`, on which `σ - ρ ∈ [δ/2, T]` for `ρ ≤ δ`
  set U := Set.Ioo (3 * δ / 2) T with hUdef
  have hσ₀U : σ₀ ∈ U := by rw [hUdef, hδdef]; constructor <;> linarith
  have hUopen : IsOpen U := isOpen_Ioo
  have hUnhds : U ∈ nhds σ₀ := hUopen.mem_nhds hσ₀U
  -- `G'` continuous on `[δ,T]`, integrable on `[0,δ]`
  have hcontδ : ContinuousOn G' (Set.Icc δ T) :=
    hcont.mono (fun x hx => ⟨lt_of_lt_of_le hδ0 hx.1, hx.2⟩)
  have hint0δ : IntervalIntegrable G' volume 0 δ := by
    apply hint.mono_set
    rw [Set.uIcc_of_le hδ0.le, Set.uIcc_of_le (by linarith : (0:ℝ) ≤ T)]
    exact Set.Icc_subset_Icc le_rfl hδT.le
  -- kernel bound `K` on `[δ/2, 2σ₀]`
  set K := (δ / 2) ^ (β - 1) + T ^ (β - 1) with hKdef
  have hKbound : ∀ x : ℝ, δ / 2 ≤ x → x ≤ T → x ^ (β - 1) ≤ K := by
    intro x hx1 hx2
    have hx0 : (0 : ℝ) < x := by linarith
    have hpos1 : (0 : ℝ) ≤ (δ / 2) ^ (β - 1) := Real.rpow_nonneg (by linarith) _
    have hpos2 : (0 : ℝ) ≤ T ^ (β - 1) := Real.rpow_nonneg (by linarith) _
    by_cases he : 0 ≤ β - 1
    · have : x ^ (β - 1) ≤ T ^ (β - 1) := Real.rpow_le_rpow hx0.le hx2 he
      rw [hKdef]; linarith
    · have : x ^ (β - 1) ≤ (δ / 2) ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hx1 (by linarith)
      rw [hKdef]; linarith
  -- near part `A σ = ∫₀^δ (σ-ρ)^{β-1} G' ρ`
  have hAcont : ContinuousAt (fun σ => ∫ ρ in (0 : ℝ)..δ, (σ - ρ) ^ (β - 1) * G' ρ) σ₀ := by
    refine continuousAt_of_dominated_interval
      (bound := fun ρ => K * |G' ρ|) ?_ ?_ ?_ ?_
    · -- measurability near σ₀
      filter_upwards [hUnhds] with σ hσU
      obtain ⟨hσlo, _⟩ := hσU
      rw [Set.uIoc_of_le hδ0.le]
      have hkcont : ContinuousOn (fun ρ => (σ - ρ) ^ (β - 1)) (Set.Ioc (0:ℝ) δ) :=
        (continuousOn_const.sub continuousOn_id).rpow_const
          (fun ρ hρ => Or.inl (show σ - ρ ≠ 0 by nlinarith [hρ.2]))
      have hk : AEStronglyMeasurable (fun ρ => (σ - ρ) ^ (β - 1))
          (volume.restrict (Set.Ioc (0 : ℝ) δ)) := hkcont.aestronglyMeasurable measurableSet_Ioc
      have hg : AEStronglyMeasurable G' (volume.restrict (Set.Ioc (0 : ℝ) δ)) :=
        hint0δ.1.aestronglyMeasurable
      exact hk.mul hg
    · -- domination near σ₀
      filter_upwards [hUnhds] with σ hσU
      refine ae_of_all _ (fun ρ hρ => ?_)
      rw [Set.uIoc_of_le hδ0.le] at hρ
      obtain ⟨hρ0, hρδ⟩ := hρ
      obtain ⟨hσlo, hσhi⟩ := hσU
      have hk0 : (0 : ℝ) ≤ (σ - ρ) ^ (β - 1) := Real.rpow_nonneg (by linarith) _
      have hkle : (σ - ρ) ^ (β - 1) ≤ K := hKbound (σ - ρ) (by linarith) (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
      exact mul_le_mul hkle (le_refl _) (abs_nonneg _) (le_trans hk0 hkle)
    · -- bound integrable
      exact (hint0δ.abs).const_mul K
    · -- pointwise continuity in σ
      refine ae_of_all _ (fun ρ hρ => ?_)
      rw [Set.uIoc_of_le hδ0.le] at hρ
      obtain ⟨hρ0, hρδ⟩ := hρ
      have hne : σ₀ - ρ ≠ 0 := by linarith
      exact (((continuous_id.sub continuous_const).continuousAt).rpow_const
        (Or.inl hne)).mul continuousAt_const
  -- far part `rlInt δ β G'` continuous at σ₀
  have hBcont : ContinuousAt (rlInt δ β G') σ₀ :=
    (rlInt_continuousOn hβ hcontδ).continuousAt (Icc_mem_nhds hδσ₀ hσ₀T)
  -- identity `rlInt 0 β G' σ = Γβ⁻¹ A σ + rlInt δ β G' σ` on `U`
  have hsplit : ∀ σ ∈ U, rlInt 0 β G' σ
      = (Real.Gamma β)⁻¹ * (∫ ρ in (0 : ℝ)..δ, (σ - ρ) ^ (β - 1) * G' ρ) + rlInt δ β G' σ := by
    intro σ hσU
    obtain ⟨hσlo, hσhi⟩ := hσU
    have hσδ : δ ≤ σ := by linarith
    have hint_near : IntervalIntegrable (fun ρ => (σ - ρ) ^ (β - 1) * G' ρ) volume 0 δ := by
      have hkcont : ContinuousOn (fun ρ => (σ - ρ) ^ (β - 1)) (Set.uIcc 0 δ) := by
        rw [Set.uIcc_of_le hδ0.le]
        refine (continuousOn_const.sub continuousOn_id).rpow_const (fun ρ hρ => Or.inl ?_)
        simp only [Pi.sub_apply, id_eq]
        exact (show (0:ℝ) < σ - ρ by nlinarith [hρ.2]).ne'
      exact hint0δ.continuousOn_mul hkcont
    have hint_far : IntervalIntegrable (fun ρ => (σ - ρ) ^ (β - 1) * G' ρ) volume δ σ :=
      (rlKernel_intervalIntegrable hβ).mul_continuousOn
        (by rw [Set.uIcc_of_le hσδ]; exact hcontδ.mono (Set.Icc_subset_Icc le_rfl hσhi.le))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_near hint_far
    simp only [rlInt]
    rw [← hadd]; ring
  -- assemble
  have hcombo : ContinuousAt
      (fun σ => (Real.Gamma β)⁻¹ * (∫ ρ in (0 : ℝ)..δ, (σ - ρ) ^ (β - 1) * G' ρ)
        + rlInt δ β G' σ) σ₀ :=
    (continuousAt_const.mul hAcont).add hBcont
  exact hcombo.congr (Filter.eventuallyEq_of_mem hUnhds (fun σ hσ => (hsplit σ hσ).symm))

/-- **Local integrability of the RL integral of an `L¹` function** (`N2`). For `β > 0` and
`G'` merely `IntervalIntegrable` on `[0,T]`, `rlInt 0 β G'` is interval-integrable on every
`[0,σ]` with `σ ≤ T`. Proof: `Γ(β)·rlInt 0 β G' ρ = ∫₀^ρ (ρ-t)^{β-1} G' t dt` is the forward
convolution `posConvolution G' (·)^{β-1}` (both truncated to `Ioo 0 T`), which is globally
integrable by `integrable_posConvolution` — the kernel `(·)^{β-1}` is integrable on `Ioo 0 T`
since `β-1 > -1`. -/
lemma rlInt_intervalIntegrable_of_int {β T : ℝ} (hβ0 : 0 < β) {G' : ℝ → ℝ}
    (hint : IntervalIntegrable G' volume 0 T) {σ : ℝ} (hσ0 : 0 < σ) (hσT : σ ≤ T) :
    IntervalIntegrable (rlInt 0 β G') volume 0 σ := by
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le hσ0 hσT
  have hΓ : Real.Gamma β ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hβ0)
  set S := Set.Ioo (0 : ℝ) T with hS
  set f := S.indicator G' with hf_def
  set g := S.indicator (fun y : ℝ => y ^ (β - 1)) with hg_def
  set L := ContinuousLinearMap.mul ℝ ℝ with hL
  -- integrability of the two truncated pieces on `Ioi 0`
  have hG'Ioo : IntegrableOn G' S volume := hint.1.mono_set Set.Ioo_subset_Ioc_self
  have hkerIoo : IntegrableOn (fun y : ℝ => y ^ (β - 1)) S volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hT0).mpr (by linarith)
  have hf : IntegrableOn f (Set.Ioi 0) volume :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr hG'Ioo).integrableOn
  have hg : IntegrableOn g (Set.Ioi 0) volume :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr hkerIoo).integrableOn
  have hWint : Integrable (MeasureTheory.posConvolution f g L volume) volume :=
    MeasureTheory.integrable_posConvolution hf hg L
  set W := MeasureTheory.posConvolution f g L volume with hW
  -- `W ρ = Γ(β) · rlInt 0 β G' ρ` on `Ioc 0 σ`
  have hWval : ∀ ρ ∈ Set.Ioc (0 : ℝ) σ, W ρ = Real.Gamma β * rlInt 0 β G' ρ := by
    intro ρ hρ
    obtain ⟨hρ0, hρσ⟩ := hρ
    have hρT : ρ ≤ T := le_trans hρσ hσT
    have hWeq : W ρ = ∫ t in (0 : ℝ)..ρ, f t * g (ρ - t) := by
      rw [hW]
      simp only [MeasureTheory.posConvolution, Set.indicator_of_mem (show ρ ∈ Set.Ioi 0 from hρ0),
        hL, ContinuousLinearMap.mul_apply']
    rw [hWeq]
    have hcongr : (∫ t in (0 : ℝ)..ρ, f t * g (ρ - t))
        = ∫ t in (0 : ℝ)..ρ, (ρ - t) ^ (β - 1) * G' t := by
      apply intervalIntegral.integral_congr_ae
      rw [Set.uIoc_of_le hρ0.le]
      have hne : ∀ᵐ t ∂volume, t ≠ ρ := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne] with t ht htmem
      have htIoo : t ∈ Set.Ioo (0 : ℝ) ρ := ⟨htmem.1, lt_of_le_of_ne htmem.2 ht⟩
      have htS : t ∈ S := ⟨htIoo.1, lt_of_lt_of_le htIoo.2 hρT⟩
      have hstS : ρ - t ∈ S := ⟨by linarith [htIoo.2], by linarith [htIoo.1, hρT]⟩
      rw [hf_def, hg_def, Set.indicator_of_mem htS, Set.indicator_of_mem hstS]
      ring
    rw [hcongr, rlInt, ← mul_assoc, mul_inv_cancel₀ hΓ, one_mul]
  -- transfer integrability through the pointwise identity
  have hWI : IntegrableOn (fun ρ => (Real.Gamma β)⁻¹ * W ρ) (Set.Ioc 0 σ) volume :=
    hWint.integrableOn.const_mul _
  have hEqOn : Set.EqOn (fun ρ => (Real.Gamma β)⁻¹ * W ρ) (rlInt 0 β G') (Set.Ioc 0 σ) := by
    intro ρ hρ
    show (Real.Gamma β)⁻¹ * W ρ = rlInt 0 β G' ρ
    rw [hWval ρ hρ, ← mul_assoc, inv_mul_cancel₀ hΓ, one_mul]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hσ0.le]
  exact hWI.congr_fun hEqOn measurableSet_Ioc

set_option maxHeartbeats 1000000 in
/-- Continuity of `rlInt 0 β G'` on the whole half-open `Ioc 0 T` (including the top endpoint `T`),
for `G'` continuous on `Ioc 0 T` and `L¹` on `[0,T]`. Strengthens `rlInt_continuousAt_Ioo_of_int`
to the right endpoint, needed for the sharp `C²(Ioc 1 e)` Hilfer regularity. -/
lemma rlInt_continuousOn_Ioc {β T : ℝ} (hβ : 0 < β) {G' : ℝ → ℝ}
    (hcont : ContinuousOn G' (Set.Ioc 0 T)) (hint : IntervalIntegrable G' volume 0 T) :
    ContinuousOn (rlInt 0 β G') (Set.Ioc 0 T) := by
  intro σ₀ hσ₀
  obtain ⟨hσ₀0, hσ₀T⟩ := hσ₀
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le hσ₀0 hσ₀T
  set δ := σ₀ / 2 with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; linarith
  have hδσ₀ : δ < σ₀ := by rw [hδdef]; linarith
  have hδT : δ ≤ T := le_trans hδσ₀.le hσ₀T
  set U := Set.Ioo (3 * δ / 2) (2 * T) with hUdef
  have hσ₀U : σ₀ ∈ U := by rw [hUdef, hδdef]; constructor <;> linarith
  have hUnhds : U ∈ nhds σ₀ := isOpen_Ioo.mem_nhds hσ₀U
  have hcontδ : ContinuousOn G' (Set.Icc δ T) :=
    hcont.mono (fun x hx => ⟨lt_of_lt_of_le hδ0 hx.1, hx.2⟩)
  have hint0δ : IntervalIntegrable G' volume 0 δ := by
    apply hint.mono_set
    rw [Set.uIcc_of_le hδ0.le, Set.uIcc_of_le (by linarith : (0:ℝ) ≤ T)]
    exact Set.Icc_subset_Icc le_rfl hδT
  set K := (δ / 2) ^ (β - 1) + (2 * T) ^ (β - 1) with hKdef
  have hKbound : ∀ x : ℝ, δ / 2 ≤ x → x ≤ 2 * T → x ^ (β - 1) ≤ K := by
    intro x hx1 hx2
    have hx0 : (0 : ℝ) < x := by linarith
    have hpos1 : (0 : ℝ) ≤ (δ / 2) ^ (β - 1) := Real.rpow_nonneg (by linarith) _
    have hpos2 : (0 : ℝ) ≤ (2 * T) ^ (β - 1) := Real.rpow_nonneg (by linarith) _
    by_cases he : 0 ≤ β - 1
    · have : x ^ (β - 1) ≤ (2 * T) ^ (β - 1) := Real.rpow_le_rpow hx0.le hx2 he
      rw [hKdef]; linarith
    · have : x ^ (β - 1) ≤ (δ / 2) ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hx1 (by linarith)
      rw [hKdef]; linarith
  have hAcont : ContinuousAt (fun σ => ∫ ρ in (0 : ℝ)..δ, (σ - ρ) ^ (β - 1) * G' ρ) σ₀ := by
    refine continuousAt_of_dominated_interval (bound := fun ρ => K * |G' ρ|) ?_ ?_ ?_ ?_
    · filter_upwards [hUnhds] with σ hσU
      obtain ⟨hσlo, _⟩ := hσU
      rw [Set.uIoc_of_le hδ0.le]
      have hkcont : ContinuousOn (fun ρ => (σ - ρ) ^ (β - 1)) (Set.Ioc (0:ℝ) δ) :=
        (continuousOn_const.sub continuousOn_id).rpow_const
          (fun ρ hρ => Or.inl (show σ - ρ ≠ 0 by nlinarith [hρ.2]))
      exact (hkcont.aestronglyMeasurable measurableSet_Ioc).mul hint0δ.1.aestronglyMeasurable
    · filter_upwards [hUnhds] with σ hσU
      refine ae_of_all _ (fun ρ hρ => ?_)
      rw [Set.uIoc_of_le hδ0.le] at hρ
      obtain ⟨hρ0, hρδ⟩ := hρ
      obtain ⟨hσlo, hσhi⟩ := hσU
      have hk0 : (0 : ℝ) ≤ (σ - ρ) ^ (β - 1) := Real.rpow_nonneg (by linarith) _
      have hkle : (σ - ρ) ^ (β - 1) ≤ K := hKbound (σ - ρ) (by linarith) (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
      exact mul_le_mul hkle (le_refl _) (abs_nonneg _) (le_trans hk0 hkle)
    · exact (hint0δ.abs).const_mul K
    · refine ae_of_all _ (fun ρ hρ => ?_)
      rw [Set.uIoc_of_le hδ0.le] at hρ
      obtain ⟨hρ0, hρδ⟩ := hρ
      have hne : σ₀ - ρ ≠ 0 := by linarith
      exact (((continuous_id.sub continuous_const).continuousAt).rpow_const
        (Or.inl hne)).mul continuousAt_const
  have hBcont : ContinuousWithinAt (rlInt δ β G') (Set.Ioc δ T) σ₀ :=
    ((rlInt_continuousOn hβ hcontδ) σ₀ ⟨hδσ₀.le, hσ₀T⟩).mono Set.Ioc_subset_Icc_self
  have hcombo : ContinuousWithinAt
      (fun σ => (Real.Gamma β)⁻¹ * (∫ ρ in (0 : ℝ)..δ, (σ - ρ) ^ (β - 1) * G' ρ)
        + rlInt δ β G' σ) (Set.Ioc δ T) σ₀ :=
    (hAcont.continuousWithinAt.const_mul _).add hBcont
  have hsplit : Set.EqOn (rlInt 0 β G')
      (fun σ => (Real.Gamma β)⁻¹ * (∫ ρ in (0 : ℝ)..δ, (σ - ρ) ^ (β - 1) * G' ρ)
        + rlInt δ β G' σ) (Set.Ioc δ T) := by
    intro σ hσ
    obtain ⟨hσlo, hσhi⟩ := hσ
    have hint_near : IntervalIntegrable (fun ρ => (σ - ρ) ^ (β - 1) * G' ρ) volume 0 δ := by
      have hkcont : ContinuousOn (fun ρ => (σ - ρ) ^ (β - 1)) (Set.uIcc 0 δ) := by
        rw [Set.uIcc_of_le hδ0.le]
        refine (continuousOn_const.sub continuousOn_id).rpow_const (fun ρ hρ => Or.inl ?_)
        simp only [Pi.sub_apply, id_eq]
        exact (show (0 : ℝ) < σ - ρ by nlinarith [hρ.2]).ne'
      exact hint0δ.continuousOn_mul hkcont
    have hint_far : IntervalIntegrable (fun ρ => (σ - ρ) ^ (β - 1) * G' ρ) volume δ σ :=
      (rlKernel_intervalIntegrable hβ).mul_continuousOn
        (by rw [Set.uIcc_of_le hσlo.le]; exact hcontδ.mono (Set.Icc_subset_Icc le_rfl hσhi))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_near hint_far
    simp only [rlInt]
    rw [← hadd]; ring
  have hWithinIcc : ContinuousWithinAt (rlInt 0 β G') (Set.Ioc δ T) σ₀ :=
    hcombo.congr hsplit (hsplit ⟨hδσ₀, hσ₀T⟩)
  refine hWithinIcc.mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Set.Ioi δ, isOpen_Ioi, hδσ₀, fun x hx => ⟨hx.1, hx.2.2⟩⟩

/-- **Product integrability** (`N3`). For `G'` continuous on `Ioc 0 T` and `L¹` on `[0,T]`, the
RL-type integrand `(τ-σ)^{κ-1} · (rlInt 0 β G' σ)` is interval-integrable on `[0,τ]` (`τ < T`).
Split at `δ = τ/2`: near `[0,δ]` the kernel is bounded (`σ ≤ δ < τ`) and `rlInt 0 β G'` is `L¹`
(N2); far `[δ,τ]` the kernel is the singular `rlKernel` and `rlInt 0 β G'` is continuous (N1). -/
lemma rlInt_kernel_mul_intervalIntegrable {β κ T : ℝ} (hβ0 : 0 < β) (hκ0 : 0 < κ) {G' : ℝ → ℝ}
    (hcont : ContinuousOn G' (Set.Ioc 0 T)) (hint : IntervalIntegrable G' volume 0 T)
    {τ : ℝ} (hτ0 : 0 < τ) (hτT : τ < T) :
    IntervalIntegrable (fun σ => (τ - σ) ^ (κ - 1) * rlInt 0 β G' σ) volume 0 τ := by
  set δ := τ / 2 with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; linarith
  have hδτ : δ < τ := by rw [hδdef]; linarith
  have hnear : IntervalIntegrable (fun σ => (τ - σ) ^ (κ - 1) * rlInt 0 β G' σ) volume 0 δ := by
    have hwL1 : IntervalIntegrable (rlInt 0 β G') volume 0 δ :=
      rlInt_intervalIntegrable_of_int hβ0 hint hδ0 (le_trans hδτ.le hτT.le)
    have hkcont : ContinuousOn (fun σ => (τ - σ) ^ (κ - 1)) (Set.uIcc 0 δ) := by
      rw [Set.uIcc_of_le hδ0.le]
      refine (continuousOn_const.sub continuousOn_id).rpow_const (fun σ hσ => Or.inl ?_)
      simp only [Pi.sub_apply, id_eq]
      exact (show (0 : ℝ) < τ - σ by nlinarith [hσ.2]).ne'
    exact hwL1.continuousOn_mul hkcont
  have hfar : IntervalIntegrable (fun σ => (τ - σ) ^ (κ - 1) * rlInt 0 β G' σ) volume δ τ := by
    have hwcont : ContinuousOn (rlInt 0 β G') (Set.uIcc δ τ) := by
      rw [Set.uIcc_of_le hδτ.le]
      exact fun x hx => (rlInt_continuousAt_Ioo_of_int hβ0 hcont hint
        ⟨lt_of_lt_of_le hδ0 hx.1, lt_of_le_of_lt hx.2 hτT⟩).continuousWithinAt
    exact (rlKernel_intervalIntegrable hκ0).mul_continuousOn hwcont
  exact hnear.trans hfar

end HadamardFc
