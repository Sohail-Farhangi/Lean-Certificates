module

public import IET.Hierarchy
public import IET.QuotientBoundary

/-!
# Passing the hierarchy data to the rational quotient

A fibre supplied by a whole matrix measure and marked return data meets
the input predicate used in the rational quotient construction.
-/

@[expose] public section
noncomputable section

namespace IET.Hierarchy

open IET.Boundary IET.Prefix IET.QuotientLine Filter MeasureTheory

variable {Γ ι : Type*} [AddCommGroup Γ] [Countable Γ] [DecidableEq Γ]
  [Fintype ι] [DecidableEq ι] {k : ℕ}
  {g : ι → Fin k → ℤ} {f : ℕ → ι → List ι} {p : ℕ → ι → ℝ}
  {π : (Fin k → ℤ) →+ Γ} {r : Γ →+ ℝ} {H : ℝ}
  {μ ν : Measure (Phase Γ)} [IsFiniteMeasure μ] [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {θ : Phase (Fin k → ℤ)} {J : Phase Γ → Matrix ι ι ℂ}

/-- This formulation allows one to obtain the input of
'QuotientLine.boundary_subquotient' independently on each fibre. -/
theorem Marked.goodFibre (M : Marked g f p π r θ ν (densityMatrix μ ν J))
    (hp : Widths f p) (hg : ∀ a, 0 < r (π (g a))) (hr : Function.Injective r)
    (hH : 0 ≤ H) (hi : ∀ i j, Integrable (fun χ => J χ i j) μ)
    (hs : ∀ t, matrixCoeff μ J t ≠ 0 → |r t| ≤ H) :
    GoodFibre π r H (forwardLimit g f p) ν (twist θ) (densityMatrix μ ν J) := by
  obtain ⟨C,hC,_,hcone,hK,hlim⟩ := hp.forward_data g π r hg
  have hd : ∀ i j, Integrable (fun χ => densityMatrix μ ν J χ i j) ν :=
    fun i j => integrable_density (ν := ν) (hi i j)
  have hstrip := densityMatrix_strip (ν := ν) r hH hi hs
  exact ⟨fun a b => wave_add a b θ, hd, hstrip,
    (M.toReturnData hr hd hcone hlim).delta hr hC hK hstrip⟩

theorem Marked.goodFibre_of_past {β Δ κ : Type*} [AddCommGroup Δ] [Fintype κ] [DecidableEq κ]
    (M : Marked g f p π r θ ν (densityMatrix μ ν J)) (hp : Widths f p)
    (hg : ∀ a, 0 < r (π (g a))) (hr : Function.Injective r) (hH : 0 ≤ H)
    (hi : ∀ i j, Integrable (fun χ => J χ i j) μ) (S : Past β Δ κ r H μ J) :
    GoodFibre π r H (forwardLimit g f p) ν (twist θ) (densityMatrix μ ν J) :=
  M.goodFibre hp hg hr hH hi S.strip

end IET.Hierarchy

end
