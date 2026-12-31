module

public import PCoeff.CoilRealm

/-! # An unfinished prefix with fixed suffixes -/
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


/-- There are exactly n unfinished inner letters; X,Y stay
unchanged as long as switches involve only the first n letters. -/
def Prefix (r : Rows (Fin k)) (a b : Fin k) (n : ℕ) (X Y A B : List (Fin k)) :=
  Realm r a b (A ++ X) (B ++ Y) ∧ A.length = n ∧ X.Perm Y

variable {n m : ℕ}

theorem Prefix.perm (h : Prefix r a b n X Y A B) : A.Perm B := by
  have ha := h.1.clean.1
  have hb := h.1.clean.2
  refine (List.perm_ext_iff_of_nodup (List.nodup_append.mp ha).1
    (List.nodup_append.mp hb).1).mpr fun i ↦ ?_
  constructor
  · intro hi
    exact (List.mem_append.mp (h.1.perm.mem_iff.mp (List.mem_append_left X hi))).resolve_right
      fun hy ↦ ha.disjoint hi (h.2.2.mem_iff.mpr hy)
  · intro hi
    exact (List.mem_append.mp (h.1.perm.mem_iff.mpr (List.mem_append_left Y hi))).resolve_right
      fun hx ↦ hb.disjoint hi (h.2.2.mem_iff.mp hx)

theorem Prefix.clean (h : Prefix r a b n X Y A B) : A.Nodup ∧ B.Nodup :=
  ⟨(List.nodup_append.mp h.1.clean.1).1,(List.nodup_append.mp h.1.clean.2).1⟩

theorem Prefix.switch
    (h : Prefix r a b n X Y (A ++ i :: (B ++ j :: C)) (D ++ i :: (E ++ j :: F))) :
    Prefix r a b n X Y (B ++ j :: (A ++ i :: C)) (E ++ j :: (D ++ i :: F)) := by
  have hh : Realm r a b (A ++ i :: (B ++ j :: (C++X))) (D ++ i :: (E ++ j :: (F++Y))) := by
    simpa using h.1
  refine ⟨by simpa using hh.switch,?_,h.2.2⟩
  have ht := h.2.1
  simp only [List.length_append,List.length_cons] at ht ⊢
  omega

end Coil
end Hinge
end Prism
end PMix.Fixed
