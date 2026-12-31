module

public import PCoeff.HingeInner
public import PCoeff.HingeAdj
public import PCoeff.HingeDifferent

/-! # Reducing the distance to a reversed pair -/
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


def Offer (r : Rows (Fin k)) (n : ℕ) := ∃ p a b i j A B C,
  Reach r p ∧ Axis p a b (A ++ [i]) (B ++ i :: j :: C) ∧ C.length = n

theorem improve (hr : Reach r p)
    (h : Axis p a b ((A ++ j :: d :: D) ++ [i]) (B ++ i :: j :: C)) :
    Can r ∨ ∃ m < C.length, Offer r m := by
  have hn := h.1.1
  rw [h.2.2.1] at hn
  have hnd := (List.nodup_append.mp (List.nodup_cons.mp hn).2).1
  have hd : d ∈ A ++ j :: d :: D := by simp
  have hdi : d ≠ i := fun e ↦ hnd.disjoint hd (by simp [e])
  have hdj : d ≠ j := fun e ↦ (List.nodup_cons.mp
    (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1).1 (by simp [e])
  have hb := h.perm.mem_iff.mp (List.mem_append_left [i] hd)
  simp only [List.mem_append,List.mem_cons,hdi,hdj,false_or] at hb
  rcases hb with hdB | hdC
  · obtain ⟨M,N,rfl⟩ := List.append_of_mem hdB
    have hh : Axis p a b ((A++[j]) ++ d :: (D ++ i :: []))
        (M ++ d :: (N ++ i :: j :: C)) := by simpa using h
    obtain ⟨q,hq,h'⟩ := innerMove hh
    exact Or.inl (reverse_pair (A:=D ++ i :: A) (B:=N ++ i :: M) (C:=C)
      (i:=j) (w:=d) (a:=a) (b:=b) (chain hr hq) (by simpa using h'))
  · obtain ⟨M,N,rfl⟩ := List.append_of_mem hdC
    have hh : Axis p a b (A ++ j :: ([] ++ d :: (D ++ [i])))
        ((B ++ [i]) ++ j :: (M ++ d :: N)) := by simpa using h
    obtain ⟨q,hq,h'⟩ := innerMove hh
    exact Or.inr ⟨N.length,by simp; omega,q,a,b,i,j,d :: (A++j::D),M++d::B,N,
      chain hr hq,by simpa using h',rfl⟩

end Hinge

end Prism
end PMix.Fixed
