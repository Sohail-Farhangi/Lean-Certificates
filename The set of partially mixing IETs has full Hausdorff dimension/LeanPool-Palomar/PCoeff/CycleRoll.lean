module

public import PCoeff.CycleMove

/-! # Forcing a whole rotation by successively moving a narrow label to the tail -/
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

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

namespace Cycle
open Wheel
variable {P Q J : List (Fin k)}


theorem Live.roll (h : Live S q z) (hn : S.Nonempty)
    (ha : q.top = A ++ i::((J++Q)++w::P)) (hb : q.bottom = B++[w,i])
    (hj : ∀ m ∈ J, m ∈ S) (hs : 0 < ∑ m, z m) :
    ∃ v, Live S ⟨A++i::(Q++w::(P++J)),B++[w,i]⟩ v ∧
      v i = z i + spanLen J z ∧ (∀ o, o ≠ i → v o = z o) ∧
      (∑ m, v m) = (∑ m, z m) + spanLen J z ∧ 0 < ∑ m, v m := by
  induction J generalizing q z P with
  | nil =>
    simp at ha
    have hh : q = ⟨A++i::(Q++w::P),B++[w,i]⟩ := by cases q; simp_all
    subst q
    exact ⟨z,by simpa,by simp [spanLen],fun _ _ ↦ rfl,by simp [spanLen],hs⟩
  | cons j J ih =>
    simp only [List.cons_append] at ha
    obtain ⟨v,hv,hi,ho,ht⟩ := h.bottom hn ha hb hs
    have hp := hv.positive (hj j List.mem_cons_self)
      (by exact ⟨A++i::((J++Q)++w::P),by simp⟩)
    obtain ⟨y,hy,hi',ho',ht',hp'⟩ := ih hv
      (P:=P++[j]) (by simp) rfl (fun m hm ↦ hj m (List.mem_cons_of_mem _ hm)) hp
    have hu := h.1.data.1.1
    rw [ha] at hu
    have hx : spanLen J v = spanLen J z :=
      spanLen_congr (fun m hm ↦ ho m (fun he ↦
        (no_repeat hu).2.2 (by rw [← he]; simp [hm])))
    refine ⟨y,by simpa using hy,?_,fun o he ↦ (ho' _ he).trans (ho _ he),?_,hp'⟩
    · simp [hi',hi,hx,show spanLen (j::J) z = z j + spanLen J z by simp [spanLen],add_assoc]
    simp [ht',ht,hx,show spanLen (j::J) z = z j + spanLen J z by simp [spanLen],add_assoc]

end Cycle

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
