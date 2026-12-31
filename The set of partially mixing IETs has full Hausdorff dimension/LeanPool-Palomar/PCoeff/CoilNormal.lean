module

public import PCoeff.CoilPlaced
public import PCoeff.CoilNotOne

/-! # A normal form for the solitary inner-switch orbit -/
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

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


namespace Coil
variable {P Q X Y L R M N : List (Fin k)}

variable {n m : ℕ} {J K P₁ P₂ Q₁ Q₂ : List (Fin k)}


/-- The shortest-distance argument adapts Fickenscher's Theorem 3.1
(arXiv:1212.6742).  We need only a non-reversal with one parity constraint,
not a connected-component classification. -/
theorem normal (h : Axis r a b A B) (hs : Solitary r) (hn : B ≠ A.reverse) :
    ∃ p X Y, Reach r p ∧ Axis p a b X Y ∧ Pattern X Y := by
  have hm : Prefix r a b A.length [] [] A B :=
    ⟨by simpa using (show Realm r a b A B from ⟨r,reach_self r,h⟩),rfl,by simp⟩
  have ha : 0 < A.length := by
    by_contra! hh
    have h₁ : A = [] := List.length_eq_zero_iff.mp (by omega)
    have h₂ : B = [] := List.length_eq_zero_iff.mp (by have := h.perm.length_eq; omega)
    exact hn (by simp [h₁,h₂])
  obtain ⟨P,Q,U,hu,_,_,hp,he⟩ := hm.pulled ha
  have hP : P ≠ [] := fun e ↦ hn (he e)
  obtain ⟨X,Y,hr,hl,hx⟩ := hp.finish
  simp only [List.append_nil] at hr
  have hn' := not_one hr hl.perm (fun h₀ ↦ hP (List.length_eq_zero_iff.mp
    (by simpa [h₀] using hx.symm))) hu
  have ht := (hl.last hu).pattern (a:=a) (b:=b) hs (.refl []) hr (.inr hn')
  obtain ⟨p,hp',hp''⟩ := hr
  exact ⟨p,_,_,hp',hp'',ht⟩

end Coil
end Hinge
end Prism
end PMix.Fixed
