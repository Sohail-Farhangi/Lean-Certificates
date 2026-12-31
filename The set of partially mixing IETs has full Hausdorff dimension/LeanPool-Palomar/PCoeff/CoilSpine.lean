module

public import PCoeff.CoilTrivial
public import PCoeff.CoilRestrict

/-! # The effective reversal in a non-reversal chart -/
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

open PMix.Fixed.RankBand.Relay.Loft.Reflected
variable {v : Fin k → ℝ}


structure Spine (p : Rows (Fin k)) (L : List (Fin k)) : Prop where
  top : L.Sublist p.top
  bot : L.reverse.Sublist p.bottom
  degree : L.length % 4 = 1
  outside : ∀ v, height p v = 0 → ∀ i, i ∉ L → v i = 0

theorem trim (a b : Fin k) (A U C : List (Fin k)) :
    (a::(U++[b])).Sublist (a::((A++U++C)++[b])) := by
  have hu : U.Sublist (A++U++C) :=
    (List.sublist_append_right A U).trans (List.sublist_append_left _ _)
  exact (hu.append_right [b]).cons_cons _

theorem Pattern.spine (h : Pattern X Y) (hp : Axis p a b X Y) :
    Faithful p ∨ ∃ L, Spine p L := by
  rcases h with he|⟨A,B,U,C,D,ha,hc,hu,rfl,rfl⟩
  · exact .inl (trivial hp he)
  right
  refine ⟨a::(U++[b]),?_,?_,?_,?_⟩
  · rw [hp.2.2.1]; exact trim a b A U C
  · rw [hp.2.2.2]; simp
  · simp; omega
  intro v hv i hi
  obtain ⟨hx,hy⟩ := quiet_pair (inner hp hv) (axis_nodup hp) ha hc
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,not_or] at hi
  have ht := (hp.mem hi.1 hi.2.2).1
  simp only [List.mem_append,hi.2.1,or_false] at ht
  exact ht.elim (hx i) (hy i)

end Coil
end Hinge
end Prism
end PMix.Fixed
