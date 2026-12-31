module

public import PCoeff.CoilLeading

/-! # At most one odd block, necessarily of length 3 modulo 4 -/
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


theorem Laid.pattern (h : Laid X Y) (hs : Solitary r) (he : A.Perm B)
    (hh : Realm r a b (A++X) (B++Y)) (hn : Neighbor A B ∨ Y ≠ X.reverse) :
    Pattern X Y := by
  induction h generalizing A B with
  | nil => exact .inl .nil
  | @add U X Y hu h ih =>
    have hp := leading hs he hu hh h hn
    have ht := ih (he.append (List.reverse_perm U).symm) (by simpa using hh)
      (.inl ⟨A,B,U,he,hu,rfl,rfl⟩)
    by_cases h₂ : U.length % 2 = 0
    · exact ht.prepend h₂
    rcases ht with hv|⟨C,D,V,P,Q,hc,_,hv,rfl,rfl⟩
    · exact .inr ⟨[],[],U,X,Y,.nil,hv,hp.resolve_left h₂,rfl,rfl⟩
    have hj : Joined r U V := ⟨a,b,A,B,C,D,P,Q,by simpa using hh,he,hc.perm⟩
    have hV : V ≠ [] := by intro he; simp [he] at hv
    have he' := (hj.accord hs hu hV).2.2.resolve_left h₂
    omega

end Coil
end Hinge
end Prism
end PMix.Fixed
