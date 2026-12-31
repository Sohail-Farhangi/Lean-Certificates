module

public import PCoeff.HingeInner
public import PCoeff.HingeDifferent

/-! # Inner switches in a fixed marked Rauzy orbit -/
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


/-- The two exterior letters stay fixed throughout an inner switch.
See Fickenscher, arXiv:1212.6742, Definition 2.31. -/
def Realm (r : Rows (Fin k)) (a b : Fin k) (A B : List (Fin k)) :=
  ∃ p, Reach r p ∧ Axis p a b A B

theorem Realm.perm (h : Realm r a b A B) : A.Perm B := by
  obtain ⟨_,_,hp⟩ := h
  exact hp.perm

theorem Realm.clean (h : Realm r a b A B) : A.Nodup ∧ B.Nodup := by
  obtain ⟨p,_,hp⟩ := h
  have hn := hp.1.1
  rw [hp.2.2.1] at hn
  have ht := (List.nodup_append.mp (List.nodup_cons.mp hn).2).1
  exact ⟨ht,hp.perm.nodup_iff.mp ht⟩

theorem Realm.switch
    (h : Realm r a b (A ++ i :: (B ++ j :: C)) (D ++ i :: (E ++ j :: F))) :
    Realm r a b (B ++ j :: (A ++ i :: C)) (E ++ j :: (D ++ i :: F)) := by
  obtain ⟨_,hr,hp⟩ := h
  obtain ⟨q,hq,ha⟩ := innerMove hp
  exact ⟨q,chain hr hq,ha⟩

theorem Realm.last (hs : Solitary r)
    (h : Realm r a b (A ++ [i]) (B ++ [j])) : i ≠ j := by
  rintro rfl
  obtain ⟨_,hr,hp⟩ := h
  exact different hs hr hp

end Coil
end Hinge
end Prism
end PMix.Fixed
