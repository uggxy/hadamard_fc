import HadamardFc.RLDef

/-!
# Linearity of the Riemann–Liouville integral (Lemma 1.2)

`rlInt a α` is linear: it commutes with addition, subtraction, scalar multiplication, and negation.
Addition and subtraction need interval integrability of the two integrands (hence `0 < α`, `a ≤ t`
and continuity on `[a, t]`); scalar multiplication and negation are unconditional.
-/

namespace HadamardFc

open scoped Real
open intervalIntegral MeasureTheory

variable {a t α : ℝ}

/-- Additivity. -/
lemma rlInt_add {f g : ℝ → ℝ} (hα : 0 < α) (hat : a ≤ t)
    (hf : ContinuousOn f (Set.Icc a t)) (hg : ContinuousOn g (Set.Icc a t)) :
    rlInt a α (fun s => f s + g s) t = rlInt a α f t + rlInt a α g t := by
  unfold rlInt
  rw [← mul_add, ← intervalIntegral.integral_add
        (rlIntegrand_intervalIntegrable hα hat hf) (rlIntegrand_intervalIntegrable hα hat hg)]
  congr 1
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  ring

/-- Subtractivity. -/
lemma rlInt_sub {f g : ℝ → ℝ} (hα : 0 < α) (hat : a ≤ t)
    (hf : ContinuousOn f (Set.Icc a t)) (hg : ContinuousOn g (Set.Icc a t)) :
    rlInt a α (fun s => f s - g s) t = rlInt a α f t - rlInt a α g t := by
  unfold rlInt
  rw [← mul_sub, ← intervalIntegral.integral_sub
        (rlIntegrand_intervalIntegrable hα hat hf) (rlIntegrand_intervalIntegrable hα hat hg)]
  congr 1
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  ring

/-- Scalar multiplication (left constant). Unconditional. -/
lemma rlInt_const_mul (c : ℝ) (f : ℝ → ℝ) :
    rlInt a α (fun s => c * f s) t = c * rlInt a α f t := by
  unfold rlInt
  have h : (fun s => (t - s) ^ (α - 1) * (c * f s))
      = (fun s => c * ((t - s) ^ (α - 1) * f s)) := by
    funext s; ring
  rw [h, intervalIntegral.integral_const_mul]
  ring

/-- Negation. Unconditional. -/
lemma rlInt_neg (f : ℝ → ℝ) :
    rlInt a α (fun s => -f s) t = -rlInt a α f t := by
  unfold rlInt
  simp_rw [mul_neg, intervalIntegral.integral_neg]
  ring

end HadamardFc
