module

public import PCoeff.InkTracePath
public import PCoeff.InkContact

/-! # First encounter with a nonzero endpoint -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Ink
variable {F' : ℝ → ℝ} {n : ℕ} {y : Fin k → ℝ} {C D E : List (Fin k)}


def Meets (p : Rows (Fin k)) (v : Fin k → ℝ) :=
  ∃ i A, v i ≠ 0 ∧ (p.top = A ++ [i] ∨ p.bottom = A ++ [i])

theorem meets_of_ends (h : Ends p i j) (hi : v i ≠ 0) : Meets p v := by
  obtain ⟨σ,A,B,rfl⟩ := h
  refine ⟨i,A,hi,?_⟩
  cases σ
  · exact Or.inl rfl
  exact Or.inr rfl

theorem onward (hp : p.Valid) (hv : height p v = 0) (h : Walk p l q)
    (hn : Meets q v) : ∃ r, Reach p r ∧ height r v = 0 ∧
    trace v p.top = trace v r.top ∧ trace v p.bottom = trace v r.bottom ∧ Meets r v := by
  induction h with
  | nil => exact ⟨_,reach_self _,hv,rfl,rfl,hn⟩
  | @cons p q r e l he h ih =>
    by_cases hm : Meets p v
    · exact ⟨_,reach_self _,hv,rfl,rfl,hm⟩
    have hz : v e.loser = 0 := by
      by_contra hg
      apply hm
      obtain ⟨s,m,n⟩ := e
      obtain ⟨_,A,B,C,_,_,rfl,_⟩ := he
      refine ⟨n,B++m::C,hg,?_⟩
      cases s <;> simp [orient]
    have hh : height q v = 0 := by
      rw [height_step (signed he hp _),zero_step hz,hv,zero_vecMul]
    obtain ⟨r,hr,h₁,h₂,h₃,h₄⟩ := ih (he.valid hp) hh hn
    have ht := invisible he hz
    exact ⟨r,chain ((reach_self _).step he) hr,h₁,ht.1.trans h₂,ht.2.trans h₃,h₄⟩

end Ink

end Hinge

end Prism
end PMix.Fixed
