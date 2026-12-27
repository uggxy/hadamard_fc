import HadamardFc.HadBasic

/-!
# Problem data and constants of §3 (Phase 3.0)

`BVPData` bundles the data of the boundary value problem (1.1)–(1.2). The constants
`γᵢ, A, B, Δ, ω, ω̄, M, W₁, W₂, Ξ` are defined exactly as in §3 (p. 25856 and the notation line
after (3.14)). `Δ ≠ 0`, `0 ≤ L`, `0 ≤ L̄` are carried as hypotheses on the theorems that need them.

We also prove `|A| ≤ ω` and `|B| ≤ ω̄` (Lemma 2.9), via the RL sup bound and `0 ≤ log s ≤ 1`,
`0 < γ-1 ≤ 1` on `[1,e]`.
-/

namespace HadamardFc

open scoped Real BigOperators
open intervalIntegral MeasureTheory

/-- The data of the boundary value problem (1.1)–(1.2): orders `αᵢ`, types `βᵢ`, the
`k`-coefficients, and the two families of multi-point Riemann–Liouville boundary data.  Points
`θ i, η j` live in `[1, e]`. -/
structure BVPData where
  n : ℕ
  m : ℕ
  α₁ : ℝ
  α₂ : ℝ
  β₁ : ℝ
  β₂ : ℝ
  k₁ : ℝ
  k₂ : ℝ
  lam : Fin n → ℝ          -- λ_i
  δ   : Fin n → ℝ          -- δ_i  (> 0)
  θ   : Fin n → ℝ          -- θ_i  ∈ [1,e]
  mu  : Fin m → ℝ          -- μ_j
  σ   : Fin m → ℝ          -- σ_j  (> 0)
  η   : Fin m → ℝ          -- η_j  ∈ [1,e]
  hα₁ : 1 < α₁ ∧ α₁ ≤ 2
  hα₂ : 1 < α₂ ∧ α₂ ≤ 2
  hβ₁ : 0 ≤ β₁ ∧ β₁ ≤ 1
  hβ₂ : 0 ≤ β₂ ∧ β₂ ≤ 1
  hδ  : ∀ i, 0 < δ i
  hσ  : ∀ j, 0 < σ j
  hθ  : ∀ i, θ i ∈ Set.Icc 1 (Real.exp 1)
  hη  : ∀ j, η j ∈ Set.Icc 1 (Real.exp 1)

namespace BVPData
variable (P : BVPData)

/-- γ₁ = α₁ + 2β₁ − α₁β₁. -/
def γ₁ : ℝ := P.α₁ + 2 * P.β₁ - P.α₁ * P.β₁
/-- γ₂ = α₂ + 2β₂ − α₂β₂. -/
def γ₂ : ℝ := P.α₂ + 2 * P.β₂ - P.α₂ * P.β₂

/-- `A = Σ_i λ_i · I^{δ_i}_{1⁺}[(log s)^{γ₂−1}](θ_i)`. -/
noncomputable def A : ℝ :=
  ∑ i, P.lam i * rlInt 1 (P.δ i) (fun s => (Real.log s) ^ (P.γ₂ - 1)) (P.θ i)

/-- `B = Σ_j μ_j · I^{σ_j}_{1⁺}[(log s)^{γ₁−1}](η_j)`. -/
noncomputable def B : ℝ :=
  ∑ j, P.mu j * rlInt 1 (P.σ j) (fun s => (Real.log s) ^ (P.γ₁ - 1)) (P.η j)

/-- `Δ = 1 − A·B`. -/
noncomputable def Δ : ℝ := 1 - P.A * P.B

/-- `ω = Σ_i |λ_i| (θ_i − 1)^{δ_i} / Γ(δ_i + 1)`. -/
noncomputable def ω : ℝ := ∑ i, |P.lam i| * (P.θ i - 1) ^ (P.δ i) / Real.Gamma (P.δ i + 1)

/-- `ω̄ = Σ_j |μ_j| (η_j − 1)^{σ_j} / Γ(σ_j + 1)`. -/
noncomputable def ωbar : ℝ := ∑ j, |P.mu j| * (P.η j - 1) ^ (P.σ j) / Real.Gamma (P.σ j + 1)

/-- `M = (1 + ω·ω̄ + |Δ|) / |Δ|`. -/
noncomputable def M : ℝ := (1 + P.ω * P.ωbar + |P.Δ|) / |P.Δ|

/-- `W₁ = 2ω / |Δ|`. -/
noncomputable def W₁ : ℝ := 2 * P.ω / |P.Δ|

/-- `W₂ = 2ω̄ / |Δ|`. -/
noncomputable def W₂ : ℝ := 2 * P.ωbar / |P.Δ|

/-- `Ξ = |k₁|(M+W₂) + |k₂|(M+W₁) + L(M+W₂)/Γ(α₁+1) + L̄(M+W₁)/Γ(α₂+1)`,
the Banach contraction constant (3.20); `L, L̄` are the Lipschitz constants of `f, g`. -/
noncomputable def Ξ (L Lbar : ℝ) : ℝ :=
  |P.k₁| * (P.M + P.W₂) + |P.k₂| * (P.M + P.W₁)
    + L * (P.M + P.W₂) / Real.Gamma (P.α₁ + 1) + Lbar * (P.M + P.W₁) / Real.Gamma (P.α₂ + 1)

/-- `γ₁ ≥ 1` (indeed `γ₁ ∈ (1,2]`): `γ₁ − 1 = (α₁−1) + β₁(2−α₁) ≥ 0`. -/
lemma one_le_γ₁ : 1 ≤ P.γ₁ := by
  obtain ⟨h1, h2⟩ := P.hα₁; obtain ⟨h3, h4⟩ := P.hβ₁
  have : 0 ≤ P.β₁ * (2 - P.α₁) := mul_nonneg h3 (by linarith)
  unfold γ₁; nlinarith

/-- `γ₂ ≥ 1`. -/
lemma one_le_γ₂ : 1 ≤ P.γ₂ := by
  obtain ⟨h1, h2⟩ := P.hα₂; obtain ⟨h3, h4⟩ := P.hβ₂
  have : 0 ≤ P.β₂ * (2 - P.α₂) := mul_nonneg h3 (by linarith)
  unfold γ₂; nlinarith

end BVPData

/-- Helper for Lemma 2.9: a single boundary term `I^{ρ}_{1⁺}[(log s)^{γ-1}](t)` is bounded in
absolute value by `(t-1)^ρ / Γ(ρ+1)`, because the integrand is `≤ 1` on `[1,e]`. -/
lemma abs_rlInt_logpow_le {ρ γ t : ℝ} (hρ : 0 < ρ) (hγ : 1 ≤ γ)
    (ht : t ∈ Set.Icc 1 (Real.exp 1)) :
    |rlInt 1 ρ (fun s => (Real.log s) ^ (γ - 1)) t| ≤ (t - 1) ^ ρ / Real.Gamma (ρ + 1) := by
  obtain ⟨ht1, hte⟩ := ht
  have hcont : ContinuousOn (fun s => (Real.log s) ^ (γ - 1)) (Set.Icc 1 t) :=
    (Real.continuousOn_log.mono (fun s hs => (show (0:ℝ) < s by linarith [hs.1]).ne')).rpow_const
      (fun s _ => Or.inr (by linarith))
  have hbd : ∀ s ∈ Set.Icc 1 t, |(Real.log s) ^ (γ - 1)| ≤ 1 := by
    intro s hs
    obtain ⟨hs1, hst⟩ := hs
    have hlog0 : 0 ≤ Real.log s := Real.log_nonneg hs1
    have hlog1 : Real.log s ≤ 1 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (by linarith) (by linarith)
    rw [abs_of_nonneg (Real.rpow_nonneg hlog0 _)]
    exact Real.rpow_le_one hlog0 hlog1 (by linarith)
  have h := rlInt_abs_le_of_le hρ ht1 hcont hbd
  rwa [one_mul] at h

namespace BVPData
variable (P : BVPData)

/-- Lemma 2.9. `|A| ≤ ω`. -/
lemma abs_A_le_ω : |P.A| ≤ P.ω := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [abs_mul]
  calc |P.lam i| * |rlInt 1 (P.δ i) (fun s => (Real.log s) ^ (P.γ₂ - 1)) (P.θ i)|
      ≤ |P.lam i| * ((P.θ i - 1) ^ (P.δ i) / Real.Gamma (P.δ i + 1)) :=
        mul_le_mul_of_nonneg_left
          (abs_rlInt_logpow_le (P.hδ i) P.one_le_γ₂ (P.hθ i)) (abs_nonneg _)
    _ = |P.lam i| * (P.θ i - 1) ^ (P.δ i) / Real.Gamma (P.δ i + 1) := by ring

/-- Lemma 2.9. `|B| ≤ ω̄`. -/
lemma abs_B_le_ωbar : |P.B| ≤ P.ωbar := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [abs_mul]
  calc |P.mu j| * |rlInt 1 (P.σ j) (fun s => (Real.log s) ^ (P.γ₁ - 1)) (P.η j)|
      ≤ |P.mu j| * ((P.η j - 1) ^ (P.σ j) / Real.Gamma (P.σ j + 1)) :=
        mul_le_mul_of_nonneg_left
          (abs_rlInt_logpow_le (P.hσ j) P.one_le_γ₁ (P.hη j)) (abs_nonneg _)
    _ = |P.mu j| * (P.η j - 1) ^ (P.σ j) / Real.Gamma (P.σ j + 1) := by ring

end BVPData
end HadamardFc
