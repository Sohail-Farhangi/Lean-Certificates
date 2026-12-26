module

public import IET.GainsLimits
public import IET.GainsBackward

/-!
# Forward arrays from a hierarchy of weighted substitutions

The hierarchy assumptions alone supply coefficient convergence, finite
support of each approximant and the common cone bound needed to truncate
the pairing with the backward coefficients.
-/

@[expose] public section
noncomputable section

namespace IET.Prefix

open Filter
open scoped Topology

variable {ι α Γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
  [AddCommGroup Γ] {f : ℕ → ι → List ι} {p : ℕ → ι → ℝ}

def approximant (g : ι → α → ℤ) (f : ℕ → ι → List ι) (p : ℕ → ι → ℝ) (n : ℕ)
    (v : α → ℤ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (forward g (towerWords f n) (fun k => (p n k : ℂ)) i j).coeff v

omit [Fintype α] in
theorem approximant_finite (g : ι → α → ℤ) (f : ℕ → ι → List ι) (p : ℕ → ι → ℝ) (n : ℕ) :
    (Function.support (approximant g f p n)).Finite := by
  let A := forward g (towerWords f n) (fun k => (p n k : ℂ))
  have hs : (⋃ i, ⋃ j, ((A i j).coeff.support : Set (α → ℤ))).Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun j => (A i j).coeff.support.finite_toSet
  apply hs.subset
  intro v hv
  by_contra hn
  apply hv
  exact Matrix.ext fun i j => Finsupp.notMem_support_iff.mp
    (show v ∉ (A i j).coeff.support from fun he => hn (Set.mem_iUnion₂.mpr ⟨i,j,he⟩))

theorem Widths.forward_data (hp : Widths f p)
    (g : ι → α → ℤ) (π : (α → ℤ) →+ Γ) (r : Γ →+ ℝ) (hg : ∀ a, 0 < r (π (g a))) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, (Function.support (approximant g f p n)).Finite) ∧
      (∀ n v, approximant g f p n v ≠ 0 → ∀ e, |(v e : ℝ)| ≤ C * |r (π v)|) ∧
      (∀ v, forwardLimit g f p v ≠ 0 → ∀ e, |(v e : ℝ)| ≤ C * |r (π v)|) ∧
      ∀ v i j, Tendsto (fun n => approximant g f p n v i j)
        atTop (𝓝 (forwardLimit g f p v i j)) := by
  obtain ⟨C, hC, hbound⟩ := cone_constant g (r.comp π) hg
  have hcone (n : ℕ) (v : α → ℤ) (i j : ι) (h : approximant g f p n v i j ≠ 0) :
      ∀ e, |(v e : ℝ)| ≤ C * |r (π v)| :=
    forward_cone g (towerWords f n) (fun k => (p n k : ℂ)) i j π r C hC hbound v h
  refine ⟨C, hC, approximant_finite g f p, ?_, ?_, hp.converges g π r hg⟩
  · intro n v hv
    have hex : ∃ i j, approximant g f p n v i j ≠ 0 := by
      by_contra! hz
      exact hv (Matrix.ext fun i j => hz i j)
    obtain ⟨i, j, hij⟩ := hex
    exact hcone n v i j hij
  · intro v hv
    have hex : ∃ i j, forwardLimit g f p v i j ≠ 0 := by
      by_contra! hz
      exact hv (Matrix.ext fun i j => hz i j)
    obtain ⟨i, j, hij⟩ := hex
    obtain ⟨n, hn⟩ := ((hp.converges g π r hg v i j).eventually_ne hij).exists
    exact hcone n v i j hn

end IET.Prefix

end
