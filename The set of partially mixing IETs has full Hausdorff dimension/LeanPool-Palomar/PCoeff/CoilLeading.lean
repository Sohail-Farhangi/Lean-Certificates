module

public import PCoeff.CoilPattern

/-! # A neighboring block witnesses the one-block congruence -/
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


def Neighbor (A B : List (Fin k)) :=
  ∃ P Q U, P.Perm Q ∧ U ≠ [] ∧ A = P++U ∧ B = Q++U.reverse

theorem leading (hs : Solitary r) (he : A.Perm B) (hu : U ≠ [])
    (h : Realm r a b (A ++ (U++X)) (B ++ (U.reverse++Y)))
    (ht : Laid X Y) (hn : Neighbor A B ∨ U.reverse++Y ≠ (U++X).reverse) :
    Proper U.length := by
  cases ht with
  | nil =>
    have h₀ : Neighbor A B := hn.resolve_right (by simp)
    obtain ⟨P,Q,V,hp,hv,rfl,rfl⟩ := h₀
    have hj : Joined r V U := ⟨a,b,P,Q,[],[],[],[],by simpa using h,hp,by simp⟩
    exact (hj.accord hs hv hu).2.1
  | @add V C D hv _ =>
    have hj : Joined r U V := ⟨a,b,A,B,[],[],C,D,by simpa using h,he,by simp⟩
    exact (hj.accord hs hu hv).1

theorem Pattern.prepend (h : Pattern X Y) (hu : U.length % 2 = 0) :
    Pattern (U++X) (U.reverse++Y) := by
  rcases h with h|⟨A,B,V,C,D,h₁,h₂,h₃,rfl,rfl⟩
  · exact .inl (.add hu h)
  exact .inr ⟨U++A,U.reverse++B,V,C,D,.add hu h₁,h₂,h₃,by simp,by simp⟩

end Coil
end Hinge
end Prism
end PMix.Fixed
