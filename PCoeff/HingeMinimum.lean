module

public import PCoeff.HingeImprove

/-! # A minimal suffix produces a fan -/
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


theorem minimal (h : ∃ n, Offer r n) : Can r := by
  obtain ⟨p,a,b,i,j,A,B,C,hr,ha,hn⟩ := Nat.find_spec h
  have hh := ha.1.2.1
  rw [ha.2.2.2] at hh
  have hi := (List.nodup_append.mp (List.nodup_cons.mp hh).2).1
  have hji : j ≠ i := fun e ↦ (List.nodup_cons.mp
    (List.nodup_append.mp hi).2.1).1 (by simp [e])
  have hj := ha.perm.mem_iff.mpr (show j ∈ B ++ i :: j :: C by simp)
  simp only [List.mem_append,List.mem_singleton,hji,or_false] at hj
  obtain ⟨M,N,rfl⟩ := List.append_of_mem hj
  cases N with
  | nil => exact reverse_pair (A:=M) (B:=B) (C:=C) (i:=j) (w:=i) (a:=a) (b:=b) hr (by simpa using ha)
  | cons d N =>
    rcases improve hr ha with hc | ⟨m,hm,h'⟩
    · exact hc
    · exact ((Nat.find_min h (hm.trans_eq hn)) h').elim

end Hinge

end Prism
end PMix.Fixed
