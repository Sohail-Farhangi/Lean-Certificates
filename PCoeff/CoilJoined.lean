module

public import PCoeff.CoilNoBlock

/-! # Pairs of marked reversed blocks in a common orbit -/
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


def Joined (r : Rows (Fin k)) (U V : List (Fin k)) : Prop :=
  ∃ a b A B C D P Q, Realm r a b (A ++ U ++ C ++ V ++ P)
    (B ++ U.reverse ++ D ++ V.reverse ++ Q) ∧ A.Perm B ∧ C.Perm D

theorem Joined.size (h : Joined r U V) (hs : Solitary r) (hu : U ≠ []) (hv : V ≠ []) :
    2 ≤ U.length ∧ 2 ≤ V.length := by
  obtain ⟨a,b,A,B,C,D,P,Q,h,hA,hC⟩ := h
  exact ⟨no_block (X:=C++V++P) (Y:=D++V.reverse++Q) (a:=a) (b:=b) hs
      (by simpa using h) hA hu,
    no_block hs h ((hA.append (List.reverse_perm U).symm).append hC) hv⟩

theorem strip (h : 2 ≤ U.length) : ∃ i j A, U = i :: (A ++ [j]) := by
  cases U with
  | nil => simp at h
  | cons i U =>
    obtain ⟨A,j,rfl⟩ := peel (show U ≠ [] by intro he; simp [he] at h)
    exact ⟨i,j,A,rfl⟩

theorem swapped (a b c d : Fin k) : [a,b,c,d].Perm [b,a,d,c] :=
  ((List.Perm.swap b a [c,d]).trans ((List.Perm.swap d c []).cons a |>.cons b))

end Coil
end Hinge
end Prism
end PMix.Fixed
