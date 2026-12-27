import HadamardFc.RLDef

/-!
# Hadamard fractional integral on `[1, e]` (Phase 2.0)

Definition 2.2 of the paper, with base point `1`:

  `(ᴴI^α f)(t) = 1/Γ(α) · ∫_1^t (log (t/s)) ^ (α-1) · f s / s ds`.

The key strategy (see CONVENTIONS.md) is the change of variables `s = e^σ`, which turns a Hadamard integral
into a Riemann–Liouville integral on `[0, ·]`:

  `hadInt α f (e^τ) = rlInt 0 α (f ∘ exp) τ`   (`hadInt_eq_rlInt`),

because `ds/s = dσ` and `log(e^τ / e^σ) = τ - σ`. We prove this once (via the one-dimensional
change-of-variables theorem `integral_image_eq_integral_abs_deriv_smul`, which needs no continuity
or integrability hypotheses) and then transfer every Phase-1 property to `hadInt`.
-/

namespace HadamardFc

open scoped Real
open intervalIntegral MeasureTheory

/-- Hadamard fractional integral of order `α` (base point `1`), Definition 2.2:
`(ᴴI^α f)(t) = 1/Γ(α) · ∫_1^t (log (t/s)) ^ (α-1) · f s / s ds`. -/
noncomputable def hadInt (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ s in (1:ℝ)..t, (Real.log (t / s)) ^ (α - 1) * f s / s

/-- The Hadamard integral at the base point `t = 1` is `0`. -/
@[simp] lemma hadInt_self (α : ℝ) (f : ℝ → ℝ) : hadInt α f 1 = 0 := by
  simp [hadInt]

/-- At order `1` the Hadamard integral is `∫_1^t f s / s ds` (this is `ᴴI¹`, used for the
`k`-terms of the operator `F`). -/
lemma hadInt_one (f : ℝ → ℝ) (t : ℝ) : hadInt 1 f t = ∫ s in (1:ℝ)..t, f s / s := by
  simp [hadInt, Real.Gamma_one, Real.rpow_zero]

/-- The image of `[0, τ]` under `exp` is `[1, e^τ]`. -/
lemma exp_image_Icc {τ : ℝ} : Real.exp '' Set.Icc 0 τ = Set.Icc 1 (Real.exp τ) := by
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨x, ⟨hx0, hxτ⟩, rfl⟩
    exact ⟨by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hx0, Real.exp_le_exp.mpr hxτ⟩
  · rintro ⟨hy1, hy2⟩
    have hy0 : 0 < y := by linarith
    refine ⟨Real.log y, ⟨Real.log_nonneg hy1, ?_⟩, Real.exp_log hy0⟩
    rw [← Real.log_exp τ]
    exact Real.log_le_log hy0 hy2

/-- **Transfer theorem.** Under `s = e^σ`, a Hadamard integral at `e^τ` equals the
Riemann–Liouville integral on `[0, τ]` of `f ∘ exp`. No continuity hypothesis on `f` is needed:
the one-dimensional change-of-variables theorem handles the singular kernel directly. -/
theorem hadInt_eq_rlInt (α : ℝ) (f : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    hadInt α f (Real.exp τ) = rlInt 0 α (fun σ => f (Real.exp σ)) τ := by
  unfold hadInt rlInt
  congr 1
  have hle : (1 : ℝ) ≤ Real.exp τ := Real.one_le_exp hτ
  rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← exp_image_Icc (τ := τ),
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
        (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ]
  refine intervalIntegral.integral_congr (fun σ _ => ?_)
  have hlog : Real.log (Real.exp τ / Real.exp σ) = τ - σ := by
    rw [← Real.exp_sub, Real.log_exp]
  rw [abs_of_pos (Real.exp_pos σ), smul_eq_mul, hlog]
  field_simp

end HadamardFc
