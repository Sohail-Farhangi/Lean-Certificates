module

public import PCoeff.CoilOpposition
public import PCoeff.CoilEnds

/-! # Extracting one reversed block, proper if the prefix was not reversed -/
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


def Pulled (r : Rows (Fin k)) (a b : Fin k) (X Y A B : List (Fin k)) :=
  ∃ P Q U, U ≠ [] ∧ P.length < A.length ∧ P.length + U.length = A.length ∧
    Prefix r a b P.length (U++X) (U.reverse++Y) P Q ∧
    (P = [] → B = A.reverse)

theorem Prefix.pulled (h : Prefix r a b n X Y A B) (hn : 0 < n) :
    Pulled r a b X Y A B := by
  rcases h.ends hn with ⟨i,C,D,rfl,rfl⟩|⟨i,j,C,D,L,R,rfl,rfl⟩
  · refine ⟨C,D,[i],by simp,by simp,by simp,⟨by simpa using h.1,rfl,by simpa using h.2.2.cons i⟩,?_⟩
    intro he
    have hd := h.perm.length_eq
    have hD : D = [] := by simpa [he] using hd
    simp [he,hD]
  have hd : ∃ m, Distance r a b n X Y m := ⟨_,i,j,C,D,L,R,h,rfl⟩
  have hl : Least r a b n X Y (Nat.find hd) := fun _ ht ↦ Nat.find_min hd ht
  have hb : Nat.find hd ≤ L.length + R.length := Nat.find_min' hd ⟨i,j,C,D,L,R,h,rfl⟩
  obtain ⟨i',j',C',D',L',R',h',he⟩ := Nat.find_spec hd

  have hm : Least r a b n X Y (L'.length + R'.length) := by rwa [he]
  have hR := hm.opposition h'
  have h₁ := h.2.1
  have h₂ := h'.2.1
  have h₃ := h.perm.length_eq
  have h₄ := h'.perm.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at h₁ h₂ h₃ h₄
  let U := j' :: (L' ++ [i'])
  have hU : U.reverse = i' :: (R'++[j']) := by simp [U,hR]
  refine ⟨C',D',U,by simp [U],by simp; omega,by simp [U]; omega,⟨?_,rfl,?_⟩,?_⟩
  · rw [hU]
    simpa [U] using h'.1
  · exact (List.reverse_perm U).symm.append h.2.2
  intro hC
  have h₅ : C'.length = 0 := by simp [hC]
  have h₇ := (hm.perm h').length_eq
  have h₆ : Least r a b n X Y (L.length + R.length) := by
    rwa [show L.length + R.length = Nat.find hd by omega]
  have hC' : C = [] := List.length_eq_zero_iff.mp (by omega)
  have hD' : D = [] := List.length_eq_zero_iff.mp (by omega)
  simp [hC',hD',h₆.opposition h]

end Coil
end Hinge
end Prism
end PMix.Fixed
