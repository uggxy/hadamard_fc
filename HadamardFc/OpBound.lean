import HadamardFc.OpDef

/-!
# Norm bound for the operator `Φ` (Phase 3.4)

We bound `Φ₁`, `Φ₂` on `[1,e]` with *separate coefficients* on each argument (D6), reproducing the
paper's constants exactly:

  `‖Φ₁ u v h₁ h₂‖ ≤ M·a₁ + W₁·a₂`,   `‖Φ₂ u v h₁ h₂‖ ≤ M·a₂ + W₂·a₁`,

where `a₁ = |k₁|·Bu + Bh₁/Γ(α₁+1)`, `a₂ = |k₂|·Bv + Bh₂/Γ(α₂+1)`, and `Bu,…` bound `|u|,…` on
`[1,e]`. All inputs are continuous on `[1,e]`. The building blocks are `abs_hadInt_le` (absorbing
`(log t)^α ≤ 1`) and `abs_hadInt_one_le` (the `ᴴI¹` case, bound `Bu`).
-/

namespace HadamardFc

open scoped Real BigOperators
open intervalIntegral MeasureTheory

/-- `(log t)^α ≤ 1` for `t ∈ [1,e]`, `0 ≤ α`. -/
lemma log_rpow_le_one {α t : ℝ} (hα : 0 ≤ α) (ht : t ∈ Set.Icc 1 (Real.exp 1)) :
    (Real.log t) ^ α ≤ 1 := by
  obtain ⟨h1, h2⟩ := ht
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg h1
  have hlog1 : Real.log t ≤ 1 := by rw [← Real.log_exp 1]; exact Real.log_le_log (by linarith) h2
  exact Real.rpow_le_one hlog0 hlog1 hα

/-- Bound for `ᴴI^α f` at `t ∈ [1,e]`: absorbs `(log t)^α ≤ 1` into `B/Γ(α+1)`. -/
lemma abs_hadInt_le {α t B : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (ht : t ∈ Set.Icc 1 (Real.exp 1))
    (hf : ContinuousOn f (Set.Icc 1 t)) (hB : ∀ s ∈ Set.Icc 1 t, |f s| ≤ B) :
    |hadInt α f t| ≤ B / Real.Gamma (α + 1) := by
  obtain ⟨ht1, hte⟩ := ht
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 1 ⟨le_refl _, ht1⟩)
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  calc |hadInt α f t| ≤ B * (Real.log t) ^ α / Real.Gamma (α + 1) :=
        hadInt_abs_le_of_le hα ht1 hf hB
    _ ≤ B / Real.Gamma (α + 1) := by
        gcongr
        exact mul_le_of_le_one_right hB0 (log_rpow_le_one hα.le ⟨ht1, hte⟩)

/-- Bound for `ᴴI¹ f` at `t ∈ [1,e]`: just `B` (since `Γ(2) = 1`). -/
lemma abs_hadInt_one_le {t B : ℝ} {f : ℝ → ℝ} (ht : t ∈ Set.Icc 1 (Real.exp 1))
    (hf : ContinuousOn f (Set.Icc 1 t)) (hB : ∀ s ∈ Set.Icc 1 t, |f s| ≤ B) :
    |hadInt 1 f t| ≤ B := by
  have h := abs_hadInt_le (α := 1) one_pos ht hf hB
  have hΓ2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; ring
  rwa [hΓ2, div_one] at h

/-- Continuity of the inner function `s ↦ k·ᴴI¹w₁(s) − ᴴI^a w₂(s)` on `[1,b]`. -/
lemma continuousOn_kHadSub {k a b : ℝ} {w₁ w₂ : ℝ → ℝ} (ha : 0 < a) (hb : 1 ≤ b)
    (hw₁ : ContinuousOn w₁ (Set.Icc 1 b)) (hw₂ : ContinuousOn w₂ (Set.Icc 1 b)) :
    ContinuousOn (fun s => k * hadInt 1 w₁ s - hadInt a w₂ s) (Set.Icc 1 b) :=
  ((hadInt_continuousOn one_pos hb hw₁).const_mul k).sub (hadInt_continuousOn ha hb hw₂)

/-- Pointwise bound for the inner function on `[1,e]`. -/
lemma abs_kHadSub_le {k a Bw₁ Bw₂ s : ℝ} {w₁ w₂ : ℝ → ℝ} (ha : 0 < a)
    (hs : s ∈ Set.Icc 1 (Real.exp 1))
    (hw₁ : ContinuousOn w₁ (Set.Icc 1 (Real.exp 1)))
    (hw₂ : ContinuousOn w₂ (Set.Icc 1 (Real.exp 1)))
    (hB₁ : ∀ r ∈ Set.Icc 1 (Real.exp 1), |w₁ r| ≤ Bw₁)
    (hB₂ : ∀ r ∈ Set.Icc 1 (Real.exp 1), |w₂ r| ≤ Bw₂) :
    |k * hadInt 1 w₁ s - hadInt a w₂ s| ≤ |k| * Bw₁ + Bw₂ / Real.Gamma (a + 1) := by
  obtain ⟨hs1, hse⟩ := hs
  have hsub : Set.Icc 1 s ⊆ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc_right hse
  calc |k * hadInt 1 w₁ s - hadInt a w₂ s|
      ≤ |k * hadInt 1 w₁ s| + |hadInt a w₂ s| := abs_sub _ _
    _ = |k| * |hadInt 1 w₁ s| + |hadInt a w₂ s| := by rw [abs_mul]
    _ ≤ |k| * Bw₁ + Bw₂ / Real.Gamma (a + 1) := by
        gcongr
        · exact abs_hadInt_one_le ⟨hs1, hse⟩ (hw₁.mono hsub) (fun r hr => hB₁ r (hsub hr))
        · exact abs_hadInt_le ha ⟨hs1, hse⟩ (hw₂.mono hsub) (fun r hr => hB₂ r (hsub hr))

/-- Generic bound for a boundary sum `|Σ_i c_i · I^{ρ_i}_{1⁺}[w](p_i)| ≤ Bw · Σ_i |c_i|(p_i-1)^{ρ_i}/Γ(ρ_i+1)`. -/
lemma abs_sum_rlInt_le {N : ℕ} (c ρ p : Fin N → ℝ) (w : ℝ → ℝ) {Bw : ℝ}
    (hρ : ∀ i, 0 < ρ i) (hp : ∀ i, p i ∈ Set.Icc 1 (Real.exp 1))
    (hwc : ContinuousOn w (Set.Icc 1 (Real.exp 1)))
    (hwB : ∀ s ∈ Set.Icc 1 (Real.exp 1), |w s| ≤ Bw) :
    |∑ i, c i * rlInt 1 (ρ i) w (p i)|
      ≤ Bw * ∑ i, |c i| * (p i - 1) ^ (ρ i) / Real.Gamma (ρ i + 1) := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [abs_mul]
  obtain ⟨hp1, hpe⟩ := hp i
  have hsub : Set.Icc 1 (p i) ⊆ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc_right hpe
  have hbnd : |rlInt 1 (ρ i) w (p i)| ≤ Bw * (p i - 1) ^ (ρ i) / Real.Gamma (ρ i + 1) :=
    rlInt_abs_le_of_le (hρ i) hp1 (hwc.mono hsub) (fun s hs => hwB s (hsub hs))
  calc |c i| * |rlInt 1 (ρ i) w (p i)|
      ≤ |c i| * (Bw * (p i - 1) ^ (ρ i) / Real.Gamma (ρ i + 1)) :=
        mul_le_mul_of_nonneg_left hbnd (abs_nonneg _)
    _ = Bw * (|c i| * (p i - 1) ^ (ρ i) / Real.Gamma (ρ i + 1)) := by ring

namespace BVPData
variable (P : BVPData)

/-- `ω ≥ 0` (a sum of nonnegative terms). -/
lemma ω_nonneg : 0 ≤ P.ω := by
  apply Finset.sum_nonneg
  intro i _
  apply div_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [(P.hθ i).1]) _))
  exact (Real.Gamma_pos_of_pos (by linarith [P.hδ i])).le

/-- `ω̄ ≥ 0`. -/
lemma ωbar_nonneg : 0 ≤ P.ωbar := by
  apply Finset.sum_nonneg
  intro j _
  apply div_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [(P.hη j).1]) _))
  exact (Real.Gamma_pos_of_pos (by linarith [P.hσ j])).le

/-- Bound for `X₁`: `|X₁| ≤ a₁ + ω·a₂`, with `a₁ = |k₁|Bu + Bh₁/Γ(α₁+1)`,
`a₂ = |k₂|Bv + Bh₂/Γ(α₂+1)`. -/
lemma abs_X₁_le {u v h₁ h₂ : ℝ → ℝ} {Bu Bv Bh₁ Bh₂ : ℝ}
    (hu : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hv : ContinuousOn v (Set.Icc 1 (Real.exp 1)))
    (hh₁ : ContinuousOn h₁ (Set.Icc 1 (Real.exp 1)))
    (hh₂ : ContinuousOn h₂ (Set.Icc 1 (Real.exp 1)))
    (hBu : ∀ s ∈ Set.Icc 1 (Real.exp 1), |u s| ≤ Bu)
    (hBv : ∀ s ∈ Set.Icc 1 (Real.exp 1), |v s| ≤ Bv)
    (hBh₁ : ∀ s ∈ Set.Icc 1 (Real.exp 1), |h₁ s| ≤ Bh₁)
    (hBh₂ : ∀ s ∈ Set.Icc 1 (Real.exp 1), |h₂ s| ≤ Bh₂) :
    |P.X₁ u v h₁ h₂| ≤ (|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1))
      + P.ω * (|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1)) := by
  have he1 : (Real.exp 1) ∈ Set.Icc (1:ℝ) (Real.exp 1) :=
    ⟨by nlinarith [Real.add_one_le_exp (1:ℝ)], le_refl _⟩
  have h12 : |P.k₁ * hadInt 1 u (Real.exp 1) - hadInt P.α₁ h₁ (Real.exp 1)|
      ≤ |P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1) :=
    abs_kHadSub_le (by linarith [P.hα₁.1]) he1 hu hh₁ hBu hBh₁
  have hwc : ContinuousOn (fun s => P.k₂ * hadInt 1 v s - hadInt P.α₂ h₂ s)
      (Set.Icc 1 (Real.exp 1)) :=
    continuousOn_kHadSub (by linarith [P.hα₂.1]) he1.1 hv hh₂
  have hwB : ∀ s ∈ Set.Icc 1 (Real.exp 1),
      |P.k₂ * hadInt 1 v s - hadInt P.α₂ h₂ s| ≤ |P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1) :=
    fun s hs => abs_kHadSub_le (by linarith [P.hα₂.1]) hs hv hh₂ hBv hBh₂
  unfold X₁
  calc |P.k₁ * hadInt 1 u (Real.exp 1) - hadInt P.α₁ h₁ (Real.exp 1)
          - ∑ i, P.lam i *
              rlInt 1 (P.δ i) (fun s => P.k₂ * hadInt 1 v s - hadInt P.α₂ h₂ s) (P.θ i)|
      ≤ |P.k₁ * hadInt 1 u (Real.exp 1) - hadInt P.α₁ h₁ (Real.exp 1)|
          + |∑ i, P.lam i *
              rlInt 1 (P.δ i) (fun s => P.k₂ * hadInt 1 v s - hadInt P.α₂ h₂ s) (P.θ i)| :=
        abs_sub _ _
    _ ≤ (|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1))
          + (|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1))
            * ∑ i, |P.lam i| * (P.θ i - 1) ^ (P.δ i) / Real.Gamma (P.δ i + 1) :=
        add_le_add h12 (abs_sum_rlInt_le P.lam P.δ P.θ _ P.hδ P.hθ hwc hwB)
    _ = (|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1))
          + P.ω * (|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1)) := by
        unfold ω; ring

/-- Bound for `X₂`: `|X₂| ≤ a₂ + ω̄·a₁`. -/
lemma abs_X₂_le {u v h₁ h₂ : ℝ → ℝ} {Bu Bv Bh₁ Bh₂ : ℝ}
    (hu : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hv : ContinuousOn v (Set.Icc 1 (Real.exp 1)))
    (hh₁ : ContinuousOn h₁ (Set.Icc 1 (Real.exp 1)))
    (hh₂ : ContinuousOn h₂ (Set.Icc 1 (Real.exp 1)))
    (hBu : ∀ s ∈ Set.Icc 1 (Real.exp 1), |u s| ≤ Bu)
    (hBv : ∀ s ∈ Set.Icc 1 (Real.exp 1), |v s| ≤ Bv)
    (hBh₁ : ∀ s ∈ Set.Icc 1 (Real.exp 1), |h₁ s| ≤ Bh₁)
    (hBh₂ : ∀ s ∈ Set.Icc 1 (Real.exp 1), |h₂ s| ≤ Bh₂) :
    |P.X₂ u v h₁ h₂| ≤ (|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1))
      + P.ωbar * (|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1)) := by
  have he1 : (Real.exp 1) ∈ Set.Icc (1:ℝ) (Real.exp 1) :=
    ⟨by nlinarith [Real.add_one_le_exp (1:ℝ)], le_refl _⟩
  have h12 : |P.k₂ * hadInt 1 v (Real.exp 1) - hadInt P.α₂ h₂ (Real.exp 1)|
      ≤ |P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1) :=
    abs_kHadSub_le (by linarith [P.hα₂.1]) he1 hv hh₂ hBv hBh₂
  have hwc : ContinuousOn (fun s => P.k₁ * hadInt 1 u s - hadInt P.α₁ h₁ s)
      (Set.Icc 1 (Real.exp 1)) :=
    continuousOn_kHadSub (by linarith [P.hα₁.1]) he1.1 hu hh₁
  have hwB : ∀ s ∈ Set.Icc 1 (Real.exp 1),
      |P.k₁ * hadInt 1 u s - hadInt P.α₁ h₁ s| ≤ |P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1) :=
    fun s hs => abs_kHadSub_le (by linarith [P.hα₁.1]) hs hu hh₁ hBu hBh₁
  unfold X₂
  calc |P.k₂ * hadInt 1 v (Real.exp 1) - hadInt P.α₂ h₂ (Real.exp 1)
          - ∑ j, P.mu j *
              rlInt 1 (P.σ j) (fun s => P.k₁ * hadInt 1 u s - hadInt P.α₁ h₁ s) (P.η j)|
      ≤ |P.k₂ * hadInt 1 v (Real.exp 1) - hadInt P.α₂ h₂ (Real.exp 1)|
          + |∑ j, P.mu j *
              rlInt 1 (P.σ j) (fun s => P.k₁ * hadInt 1 u s - hadInt P.α₁ h₁ s) (P.η j)| :=
        abs_sub _ _
    _ ≤ (|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1))
          + (|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1))
            * ∑ j, |P.mu j| * (P.η j - 1) ^ (P.σ j) / Real.Gamma (P.σ j + 1) :=
        add_le_add h12 (abs_sum_rlInt_le P.mu P.σ P.η _ P.hσ P.hη hwc hwB)
    _ = (|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1))
          + P.ωbar * (|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1)) := by
        unfold ωbar; ring

/-- Norm bound for `Φ₁` on `[1,e]` (3.4), separate coefficients (D6):
`|Φ₁(t)| ≤ M·a₁ + W₁·a₂`. -/
lemma abs_Φ₁_le (hΔ : P.Δ ≠ 0) {u v h₁ h₂ : ℝ → ℝ} {Bu Bv Bh₁ Bh₂ t : ℝ}
    (hu : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hv : ContinuousOn v (Set.Icc 1 (Real.exp 1)))
    (hh₁ : ContinuousOn h₁ (Set.Icc 1 (Real.exp 1)))
    (hh₂ : ContinuousOn h₂ (Set.Icc 1 (Real.exp 1)))
    (hBu : ∀ s ∈ Set.Icc 1 (Real.exp 1), |u s| ≤ Bu)
    (hBv : ∀ s ∈ Set.Icc 1 (Real.exp 1), |v s| ≤ Bv)
    (hBh₁ : ∀ s ∈ Set.Icc 1 (Real.exp 1), |h₁ s| ≤ Bh₁)
    (hBh₂ : ∀ s ∈ Set.Icc 1 (Real.exp 1), |h₂ s| ≤ Bh₂)
    (ht : t ∈ Set.Icc 1 (Real.exp 1)) :
    |P.Φ₁ u v h₁ h₂ t| ≤ P.M * (|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1))
      + P.W₁ * (|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1)) := by
  obtain ⟨ht1, hte⟩ := ht
  have hΔpos : 0 < |P.Δ| := abs_pos.mpr hΔ
  have hΔ0 : |P.Δ| ≠ 0 := ne_of_gt hΔpos
  have hG1 : Real.Gamma (P.α₁ + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith [P.hα₁.1]))
  have hG2 : Real.Gamma (P.α₂ + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith [P.hα₂.1]))
  have hω0 := P.ω_nonneg
  have hX₁ := P.abs_X₁_le hu hv hh₁ hh₂ hBu hBv hBh₁ hBh₂
  have hX₂ := P.abs_X₂_le hu hv hh₁ hh₂ hBu hBv hBh₁ hBh₂
  have hA := P.abs_A_le_ω
  -- bound on (log t)^(γ₁-1)
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hlp0 : 0 ≤ (Real.log t) ^ (P.γ₁ - 1) := Real.rpow_nonneg hlog0 _
  have hlp1 : (Real.log t) ^ (P.γ₁ - 1) ≤ 1 := log_rpow_le_one (by linarith [P.one_le_γ₁]) ⟨ht1, hte⟩
  -- |X₁ + A·X₂|
  have hXsum : |P.X₁ u v h₁ h₂ + P.A * P.X₂ u v h₁ h₂|
      ≤ ((|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1))
            + P.ω * (|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1)))
        + P.ω * ((|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1))
            + P.ωbar * (|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1))) := by
    calc |P.X₁ u v h₁ h₂ + P.A * P.X₂ u v h₁ h₂|
        ≤ |P.X₁ u v h₁ h₂| + |P.A * P.X₂ u v h₁ h₂| := abs_add_le _ _
      _ = |P.X₁ u v h₁ h₂| + |P.A| * |P.X₂ u v h₁ h₂| := by rw [abs_mul]
      _ ≤ _ := add_le_add hX₁ (mul_le_mul hA hX₂ (abs_nonneg _) hω0)
  -- the three pieces
  have hT1 : |(Real.log t) ^ (P.γ₁ - 1) / P.Δ * (P.X₁ u v h₁ h₂ + P.A * P.X₂ u v h₁ h₂)|
      ≤ (((|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1))
            + P.ω * (|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1)))
          + P.ω * ((|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1))
            + P.ωbar * (|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1)))) / |P.Δ| := by
    rw [abs_mul, abs_div, abs_of_nonneg hlp0, div_mul_eq_mul_div]
    gcongr
    calc (Real.log t) ^ (P.γ₁ - 1) * |P.X₁ u v h₁ h₂ + P.A * P.X₂ u v h₁ h₂|
        ≤ 1 * _ := mul_le_mul hlp1 hXsum (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hsub_t : Set.Icc 1 t ⊆ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc_right hte
  have hT2 : |P.k₁ * hadInt 1 u t| ≤ |P.k₁| * Bu := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_hadInt_one_le ⟨ht1, hte⟩ (hu.mono hsub_t) (fun r hr => hBu r (hsub_t hr))) (abs_nonneg _)
  have hT3 : |hadInt P.α₁ h₁ t| ≤ Bh₁ / Real.Gamma (P.α₁ + 1) :=
    abs_hadInt_le (by linarith [P.hα₁.1]) ⟨ht1, hte⟩ (hh₁.mono hsub_t)
      (fun r hr => hBh₁ r (hsub_t hr))
  -- assemble
  have h3 : |P.Φ₁ u v h₁ h₂ t|
      ≤ ((((|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1))
            + P.ω * (|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1)))
          + P.ω * ((|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1))
            + P.ωbar * (|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1)))) / |P.Δ|
          + |P.k₁| * Bu) + Bh₁ / Real.Gamma (P.α₁ + 1) := by
    unfold Φ₁
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hT1 hT2)) hT3)
  refine h3.trans (le_of_eq ?_)
  unfold M W₁
  field_simp
  ring

/-- Norm bound for `Φ₂` on `[1,e]` (3.4): `|Φ₂(t)| ≤ M·a₂ + W₂·a₁`. -/
lemma abs_Φ₂_le (hΔ : P.Δ ≠ 0) {u v h₁ h₂ : ℝ → ℝ} {Bu Bv Bh₁ Bh₂ t : ℝ}
    (hu : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hv : ContinuousOn v (Set.Icc 1 (Real.exp 1)))
    (hh₁ : ContinuousOn h₁ (Set.Icc 1 (Real.exp 1)))
    (hh₂ : ContinuousOn h₂ (Set.Icc 1 (Real.exp 1)))
    (hBu : ∀ s ∈ Set.Icc 1 (Real.exp 1), |u s| ≤ Bu)
    (hBv : ∀ s ∈ Set.Icc 1 (Real.exp 1), |v s| ≤ Bv)
    (hBh₁ : ∀ s ∈ Set.Icc 1 (Real.exp 1), |h₁ s| ≤ Bh₁)
    (hBh₂ : ∀ s ∈ Set.Icc 1 (Real.exp 1), |h₂ s| ≤ Bh₂)
    (ht : t ∈ Set.Icc 1 (Real.exp 1)) :
    |P.Φ₂ u v h₁ h₂ t| ≤ P.M * (|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1))
      + P.W₂ * (|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1)) := by
  obtain ⟨ht1, hte⟩ := ht
  have hΔpos : 0 < |P.Δ| := abs_pos.mpr hΔ
  have hΔ0 : |P.Δ| ≠ 0 := ne_of_gt hΔpos
  have hG1 : Real.Gamma (P.α₁ + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith [P.hα₁.1]))
  have hG2 : Real.Gamma (P.α₂ + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith [P.hα₂.1]))
  have hωb0 := P.ωbar_nonneg
  have hX₁ := P.abs_X₁_le hu hv hh₁ hh₂ hBu hBv hBh₁ hBh₂
  have hX₂ := P.abs_X₂_le hu hv hh₁ hh₂ hBu hBv hBh₁ hBh₂
  have hB := P.abs_B_le_ωbar
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hlp0 : 0 ≤ (Real.log t) ^ (P.γ₂ - 1) := Real.rpow_nonneg hlog0 _
  have hlp1 : (Real.log t) ^ (P.γ₂ - 1) ≤ 1 := log_rpow_le_one (by linarith [P.one_le_γ₂]) ⟨ht1, hte⟩
  have hXsum : |P.X₂ u v h₁ h₂ + P.B * P.X₁ u v h₁ h₂|
      ≤ ((|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1))
            + P.ωbar * (|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1)))
        + P.ωbar * ((|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1))
            + P.ω * (|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1))) := by
    calc |P.X₂ u v h₁ h₂ + P.B * P.X₁ u v h₁ h₂|
        ≤ |P.X₂ u v h₁ h₂| + |P.B * P.X₁ u v h₁ h₂| := abs_add_le _ _
      _ = |P.X₂ u v h₁ h₂| + |P.B| * |P.X₁ u v h₁ h₂| := by rw [abs_mul]
      _ ≤ _ := add_le_add hX₂ (mul_le_mul hB hX₁ (abs_nonneg _) hωb0)
  have hT1 : |(Real.log t) ^ (P.γ₂ - 1) / P.Δ * (P.X₂ u v h₁ h₂ + P.B * P.X₁ u v h₁ h₂)|
      ≤ (((|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1))
            + P.ωbar * (|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1)))
          + P.ωbar * ((|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1))
            + P.ω * (|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1)))) / |P.Δ| := by
    rw [abs_mul, abs_div, abs_of_nonneg hlp0, div_mul_eq_mul_div]
    gcongr
    calc (Real.log t) ^ (P.γ₂ - 1) * |P.X₂ u v h₁ h₂ + P.B * P.X₁ u v h₁ h₂|
        ≤ 1 * _ := mul_le_mul hlp1 hXsum (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hsub_t : Set.Icc 1 t ⊆ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc_right hte
  have hT2 : |P.k₂ * hadInt 1 v t| ≤ |P.k₂| * Bv := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_hadInt_one_le ⟨ht1, hte⟩ (hv.mono hsub_t) (fun r hr => hBv r (hsub_t hr))) (abs_nonneg _)
  have hT3 : |hadInt P.α₂ h₂ t| ≤ Bh₂ / Real.Gamma (P.α₂ + 1) :=
    abs_hadInt_le (by linarith [P.hα₂.1]) ⟨ht1, hte⟩ (hh₂.mono hsub_t)
      (fun r hr => hBh₂ r (hsub_t hr))
  have h3 : |P.Φ₂ u v h₁ h₂ t|
      ≤ ((((|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1))
            + P.ωbar * (|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1)))
          + P.ωbar * ((|P.k₁| * Bu + Bh₁ / Real.Gamma (P.α₁ + 1))
            + P.ω * (|P.k₂| * Bv + Bh₂ / Real.Gamma (P.α₂ + 1)))) / |P.Δ|
          + |P.k₂| * Bv) + Bh₂ / Real.Gamma (P.α₂ + 1) := by
    unfold Φ₂
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hT1 hT2)) hT3)
  refine h3.trans (le_of_eq ?_)
  unfold M W₂
  field_simp
  ring

end BVPData
end HadamardFc
