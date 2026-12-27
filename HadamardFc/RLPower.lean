import HadamardFc.RLDef
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Power rule for the Riemann–Liouville integral (Lemma 1.6)

* `realBetaIntegral` : `∫_0^1 x^(p-1) (1-x)^(q-1) dx = Γ(p) Γ(q) / Γ(p+q)`, obtained by bridging
  Mathlib's complex `Complex.betaIntegral`.
* `rlInt_rpow` (1.6) : `rlInt a α (fun s => (s-a)^(β-1)) t = Γ(β)/Γ(α+β) · (t-a)^(α+β-1)`.

We use the strict hypothesis `a < t`: at `a = t` with `α + β = 1` the closed form `(t-a)^(α+β-1)`
becomes `0^0 = 1` while the integral is `0`, so the identity genuinely needs `a < t`. Every use
downstream (boundary constants `A, B` at interior points; the semigroup integrand) has `a < t`.
-/

namespace HadamardFc

open scoped Real
open intervalIntegral MeasureTheory

/-- The real Beta integral, bridged from Mathlib's complex `Complex.betaIntegral`. -/
lemma realBetaIntegral {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∫ x in (0:ℝ)..1, x ^ (p - 1) * (1 - x) ^ (q - 1))
      = Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) := by
  have hcx : Complex.betaIntegral (p : ℂ) (q : ℂ)
      = ((∫ x in (0:ℝ)..1, x ^ (p - 1) * (1 - x) ^ (q - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    obtain ⟨hx0, hx1⟩ := hx
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0 (p - 1),
        Complex.ofReal_cpow (by linarith : (0:ℝ) ≤ 1 - x) (q - 1)]
    push_cast
    ring
  have hval : ((∫ x in (0:ℝ)..1, x ^ (p - 1) * (1 - x) ^ (q - 1) : ℝ) : ℂ)
      = ((Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) : ℝ) : ℂ) := by
    rw [← hcx, Complex.betaIntegral_eq_Gamma_mul_div (p : ℂ) (q : ℂ) (by simpa using hp)
          (by simpa using hq), ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
        Complex.Gamma_ofReal]
    push_cast
    ring
  exact_mod_cast hval

/-- Lemma 1.6. Power rule: the RL integral of `(s-a)^(β-1)`. -/
lemma rlInt_rpow {a t α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hat : a < t) :
    rlInt a α (fun s => (s - a) ^ (β - 1)) t
      = Real.Gamma β / Real.Gamma (α + β) * (t - a) ^ (α + β - 1) := by
  have hdpos : 0 < t - a := by linarith
  have hdne : t - a ≠ 0 := ne_of_gt hdpos
  -- substitution s = (t-a)·x + a maps [0,1] onto [a,t]
  have hstep := intervalIntegral.integral_comp_mul_add (a := (0:ℝ)) (b := 1)
    (f := fun s => (t - s) ^ (α - 1) * (s - a) ^ (β - 1)) hdne a
  simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at hstep
  rw [show t - a + a = t by ring] at hstep
  -- rewrite the substituted integrand into separated-variable form
  have hcongr : (∫ x in (0:ℝ)..1, (t - ((t - a) * x + a)) ^ (α - 1) * ((t - a) * x + a - a) ^ (β - 1))
      = (t - a) ^ (α + β - 2) * ∫ x in (0:ℝ)..1, x ^ (β - 1) * (1 - x) ^ (α - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    obtain ⟨hx0, hx1⟩ := hx
    have e1 : t - ((t - a) * x + a) = (t - a) * (1 - x) := by ring
    have e2 : (t - a) * x + a - a = (t - a) * x := by ring
    rw [e1, e2, Real.mul_rpow hdpos.le (by linarith : (0:ℝ) ≤ 1 - x),
        Real.mul_rpow hdpos.le hx0]
    have hpow : (t - a) ^ (α - 1) * (t - a) ^ (β - 1) = (t - a) ^ (α + β - 2) := by
      rw [← Real.rpow_add hdpos, show α - 1 + (β - 1) = α + β - 2 by ring]
    rw [← hpow]; ring
  -- assemble the raw integral
  have hraw : (∫ s in a..t, (t - s) ^ (α - 1) * (s - a) ^ (β - 1))
      = (t - a) ^ (α + β - 1) * (Real.Gamma β * Real.Gamma α / Real.Gamma (β + α)) := by
    have hsplit : (∫ s in a..t, (t - s) ^ (α - 1) * (s - a) ^ (β - 1))
        = (t - a) * ((t - a) ^ (α + β - 2)
            * ∫ x in (0:ℝ)..1, x ^ (β - 1) * (1 - x) ^ (α - 1)) := by
      rw [← hcongr, hstep, ← mul_assoc, mul_inv_cancel₀ hdne, one_mul]
    have hpow2 : (t - a) * (t - a) ^ (α + β - 2) = (t - a) ^ (α + β - 1) := by
      have h := Real.rpow_add hdpos 1 (α + β - 2)
      rw [Real.rpow_one] at h
      rw [show α + β - 1 = 1 + (α + β - 2) by ring, h]
    rw [hsplit, realBetaIntegral hβ hα, ← mul_assoc, hpow2]
  -- conclude
  unfold rlInt
  simp only []
  rw [hraw]
  have hΓα : Real.Gamma α ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hα)
  rw [show β + α = α + β by ring]
  field_simp

end HadamardFc
