import HadamardFc.HadDef
import HadamardFc.RLLinear
import HadamardFc.RLBound
import HadamardFc.RLCont
import HadamardFc.RLPower

/-!
# Hadamard integral: properties transferred from Riemann–Liouville (Phase 2.2–2.6)

Using the transfer theorem `hadInt_eq_rlInt` (in the form `hadInt_eq_rlInt'`, valid for `t ≥ 1`),
every Phase-1 property of `rlInt` becomes a property of `hadInt`, so nothing is proved twice:

* `hadInt_continuousOn` (2.2)
* `hadInt_abs_le_of_le`  (2.3)
* `hadInt_add/sub/const_mul/neg` (2.4)
* `hadInt_rpow_log` (2.6)

The order-1 case `hadInt_one` and the base value `hadInt_self` are in `HadDef`. The boundary RL
bound (2.8) is just `rlInt_abs_le_of_le` with base point `1`, so needs no new lemma.
-/

namespace HadamardFc

open scoped Real
open intervalIntegral MeasureTheory

variable {α : ℝ} {f g : ℝ → ℝ}

/-- Transfer at `t ≥ 1`, written with `τ = log t`. -/
lemma hadInt_eq_rlInt' (α : ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    hadInt α f t = rlInt 0 α (fun σ => f (Real.exp σ)) (Real.log t) := by
  conv_lhs => rw [← Real.exp_log (show (0:ℝ) < t by linarith)]
  exact hadInt_eq_rlInt α f (Real.log_nonneg ht)

/-- If `f` is continuous on `[1, t]`, then `σ ↦ f(e^σ)` is continuous on `[0, log t]`. -/
lemma continuousOn_comp_exp {t : ℝ} (ht : 1 ≤ t) (hf : ContinuousOn f (Set.Icc 1 t)) :
    ContinuousOn (fun σ => f (Real.exp σ)) (Set.Icc 0 (Real.log t)) := by
  apply hf.comp Real.continuous_exp.continuousOn
  intro σ hσ
  obtain ⟨h0, h1⟩ := hσ
  refine ⟨Real.one_le_exp h0, ?_⟩
  rw [← Real.exp_log (show (0:ℝ) < t by linarith)]
  exact Real.exp_le_exp.mpr h1

/-- `e^σ ∈ [1, t]` for `σ ∈ [0, log t]` (membership helper). -/
lemma exp_mem_Icc {t : ℝ} (ht : 1 ≤ t) {σ : ℝ} (hσ : σ ∈ Set.Icc 0 (Real.log t)) :
    Real.exp σ ∈ Set.Icc 1 t := by
  obtain ⟨h0, h1⟩ := hσ
  refine ⟨Real.one_le_exp h0, ?_⟩
  rw [← Real.exp_log (show (0:ℝ) < t by linarith)]
  exact Real.exp_le_exp.mpr h1

/-- Lemma 2.2. The Hadamard integral of a continuous function is continuous on `[1, b]`. -/
theorem hadInt_continuousOn {b : ℝ} (hα : 0 < α) (hb : 1 ≤ b)
    (hf : ContinuousOn f (Set.Icc 1 b)) :
    ContinuousOn (hadInt α f) (Set.Icc 1 b) := by
  have hrl : ContinuousOn (rlInt 0 α (fun σ => f (Real.exp σ))) (Set.Icc 0 (Real.log b)) :=
    rlInt_continuousOn hα (continuousOn_comp_exp hb hf)
  have hlogmap : Set.MapsTo Real.log (Set.Icc 1 b) (Set.Icc 0 (Real.log b)) := by
    intro t ht
    exact ⟨Real.log_nonneg ht.1, Real.log_le_log (by linarith [ht.1]) ht.2⟩
  have hlogcont : ContinuousOn Real.log (Set.Icc 1 b) :=
    Real.continuousOn_log.mono (fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])
  have hcomp : ContinuousOn
      (fun t => rlInt 0 α (fun σ => f (Real.exp σ)) (Real.log t)) (Set.Icc 1 b) :=
    hrl.comp hlogcont hlogmap
  exact hcomp.congr (fun t ht => hadInt_eq_rlInt' α f ht.1)

/-- Lemma 2.3. Sup bound for the Hadamard integral. -/
theorem hadInt_abs_le_of_le {t C : ℝ} (hα : 0 < α) (ht : 1 ≤ t)
    (hf : ContinuousOn f (Set.Icc 1 t)) (hbound : ∀ y ∈ Set.Icc 1 t, |f y| ≤ C) :
    |hadInt α f t| ≤ C * (Real.log t) ^ α / Real.Gamma (α + 1) := by
  rw [hadInt_eq_rlInt' α f ht]
  have h := rlInt_abs_le_of_le hα (Real.log_nonneg ht) (continuousOn_comp_exp ht hf)
    (fun σ hσ => hbound _ (exp_mem_Icc ht hσ))
  rwa [sub_zero] at h

/-- Lemma 2.4 (additivity). -/
lemma hadInt_add {t : ℝ} (hα : 0 < α) (ht : 1 ≤ t)
    (hf : ContinuousOn f (Set.Icc 1 t)) (hg : ContinuousOn g (Set.Icc 1 t)) :
    hadInt α (fun s => f s + g s) t = hadInt α f t + hadInt α g t := by
  rw [hadInt_eq_rlInt' α _ ht, hadInt_eq_rlInt' α f ht, hadInt_eq_rlInt' α g ht]
  exact rlInt_add hα (Real.log_nonneg ht) (continuousOn_comp_exp ht hf)
    (continuousOn_comp_exp ht hg)

/-- Lemma 2.4 (subtractivity). -/
lemma hadInt_sub {t : ℝ} (hα : 0 < α) (ht : 1 ≤ t)
    (hf : ContinuousOn f (Set.Icc 1 t)) (hg : ContinuousOn g (Set.Icc 1 t)) :
    hadInt α (fun s => f s - g s) t = hadInt α f t - hadInt α g t := by
  rw [hadInt_eq_rlInt' α _ ht, hadInt_eq_rlInt' α f ht, hadInt_eq_rlInt' α g ht]
  exact rlInt_sub hα (Real.log_nonneg ht) (continuousOn_comp_exp ht hf)
    (continuousOn_comp_exp ht hg)

/-- Lemma 2.4 (scalar multiple). Unconditional in `f` except `t ≥ 1`. -/
lemma hadInt_const_mul (c : ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    hadInt α (fun s => c * f s) t = c * hadInt α f t := by
  rw [hadInt_eq_rlInt' α _ ht, hadInt_eq_rlInt' α f ht]
  exact rlInt_const_mul c _

/-- Lemma 2.4 (negation). -/
lemma hadInt_neg (f : ℝ → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    hadInt α (fun s => -f s) t = -hadInt α f t := by
  rw [hadInt_eq_rlInt' α _ ht, hadInt_eq_rlInt' α f ht]
  exact rlInt_neg _

/-- Lemma 2.6. Power rule: `ᴴI^α` of `(log s)^(β-1)`. Needs `t > 1` (as the RL power rule needs a
strict interval). -/
lemma hadInt_rpow_log {β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 1 < t) :
    hadInt α (fun s => (Real.log s) ^ (β - 1)) t
      = Real.Gamma β / Real.Gamma (α + β) * (Real.log t) ^ (α + β - 1) := by
  rw [hadInt_eq_rlInt' α _ (le_of_lt ht)]
  have hlogpos : (0:ℝ) < Real.log t := Real.log_pos ht
  have h := rlInt_rpow (a := 0) hα hβ hlogpos
  simp only [Real.log_exp, sub_zero] at h ⊢
  rw [h]

end HadamardFc
