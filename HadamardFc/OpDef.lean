import HadamardFc.OpConstants

namespace HadamardFc
open scoped Real BigOperators
namespace BVPData
variable (P : BVPData)

/-- `X₁ = k₁·ᴴI¹u(e) − ᴴI^{α₁}h₁(e) − Σ_i λ_i · I^{δ_i}_{1⁺}[k₂ ᴴI¹v − ᴴI^{α₂}h₂](θ_i)`. -/
noncomputable def X₁ (u v h₁ h₂ : ℝ → ℝ) : ℝ :=
  P.k₁ * hadInt 1 u (Real.exp 1) - hadInt P.α₁ h₁ (Real.exp 1)
    - ∑ i, P.lam i *
        rlInt 1 (P.δ i) (fun s => P.k₂ * hadInt 1 v s - hadInt P.α₂ h₂ s) (P.θ i)

/-- `X₂ = k₂·ᴴI¹v(e) − ᴴI^{α₂}h₂(e) − Σ_j μ_j · I^{σ_j}_{1⁺}[k₁ ᴴI¹u − ᴴI^{α₁}h₁](η_j)`. -/
noncomputable def X₂ (u v h₁ h₂ : ℝ → ℝ) : ℝ :=
  P.k₂ * hadInt 1 v (Real.exp 1) - hadInt P.α₂ h₂ (Real.exp 1)
    - ∑ j, P.mu j *
        rlInt 1 (P.σ j) (fun s => P.k₁ * hadInt 1 u s - hadInt P.α₁ h₁ s) (P.η j)

/-- First component of the factored operator (3.13), with the nonlinearities `f,g` replaced by
arbitrary `h₁,h₂`:
`Φ₁(t) = (log t)^{γ₁−1}/Δ · (X₁ + A·X₂) − k₁·ᴴI¹u(t) + ᴴI^{α₁}h₁(t)`. -/
noncomputable def Φ₁ (u v h₁ h₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.log t) ^ (P.γ₁ - 1) / P.Δ * (P.X₁ u v h₁ h₂ + P.A * P.X₂ u v h₁ h₂)
    - P.k₁ * hadInt 1 u t + hadInt P.α₁ h₁ t

/-- Second component (3.14):
`Φ₂(t) = (log t)^{γ₂−1}/Δ · (X₂ + B·X₁) − k₂·ᴴI¹v(t) + ᴴI^{α₂}h₂(t)`. -/
noncomputable def Φ₂ (u v h₁ h₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.log t) ^ (P.γ₂ - 1) / P.Δ * (P.X₂ u v h₁ h₂ + P.B * P.X₁ u v h₁ h₂)
    - P.k₂ * hadInt 1 v t + hadInt P.α₂ h₂ t

/-- The fixed-point operator `F = (F₁,F₂)` of (3.13)–(3.14): substitute `h₁ = f(·,u,v)`,
`h₂ = g(·,u,v)` into `Φ`. -/
noncomputable def F₁ (f g : ℝ → ℝ → ℝ → ℝ) (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  P.Φ₁ u v (fun s => f s (u s) (v s)) (fun s => g s (u s) (v s)) t

noncomputable def F₂ (f g : ℝ → ℝ → ℝ → ℝ) (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  P.Φ₂ u v (fun s => f s (u s) (v s)) (fun s => g s (u s) (v s)) t

end BVPData
end HadamardFc
