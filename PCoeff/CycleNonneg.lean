module

public import PCoeff.CycleFull
public import PCoeff.CycleInf

/-! # A negative excursion in the narrow block is impossible -/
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


theorem Live.nonneg (h : Live S q z) (hn : S.Nonempty)
    (ha : q.top = A ++ i::((P++Q)++[w])) (hb : q.bottom = B++[w,i])
    (hj : ∀ m ∈ P++Q, m ∈ S) (hz : spanLen (P++Q) z = 0)
    (hi : 0 < z i) (hw : z w < 0) (ht : (∑ m, z m) = z i + z w) :
    0 ≤ spanLen P z := by
  by_contra! hneg
  let δ := min (z i) (-spanLen P z)
  have hd : 0 < δ := lt_min hi (by linarith)
  have hn' := h.1.data.1.1
  rw [ha] at hn'
  have hd' (m) (hm : m ∈ P++Q) : m ≠ i ∧ m ≠ w :=
    distinct (P:=[]) (Q:=P++Q) hn' (by simpa using hm)
  have hw' : w ≠ i := (no_repeat (A:=B) (B:=[]) (by rw [← hb]; exact h.1.data.1.2.1)).1
  let F (a b : ℝ) := δ ≤ a ∧ 0 < b ∧ ∃ v, Live S q v ∧ v i = a ∧ v w = -b ∧
    (∑ m, v m) = a-b ∧ ∀ m ∈ P++Q, v m = z m
  refine euclid (F:=F) hd ?_ (fun _ _ hf ↦ ⟨hf.1,hf.2.1⟩) ?_
  · exact ⟨z i,-z w,min_le_left _ _,neg_pos.mpr hw,z,h,rfl,by simp,by simpa using ht,fun _ _ ↦ rfl⟩
  · rintro a b ⟨hδ,hb',v,hv,hvi,hvw,hvt,hvo⟩
    rcases lt_or_gt_of_ne hv.wild.sum with hs|hs
    · right
      obtain ⟨y,hy,hyw,hyo,hyt⟩ := hv.top hn (A:=A++i::(P++Q)) (by simpa using ha) hb hs
      refine ⟨hδ,by linarith,_,hy,(hyo i hw'.symm).trans hvi,by linarith,by linarith,?_⟩
      exact fun m hm ↦ (hyo m (hd' m hm).2).trans (hvo m hm)
    left
    have hvP : spanLen P v = spanLen P z :=
      spanLen_congr (fun m hm ↦ hvo m (List.mem_append_left Q hm))
    obtain ⟨v',_,_,_,hs',hp⟩ := hv.roll hn (A:=A) (J:=P) (Q:=Q) (P:=[])
      ha hb (fun m hm ↦ hj m (List.mem_append_left Q hm)) hs
    have hz' : spanLen (P++Q) v = 0 := (spanLen_congr hvo).trans hz
    obtain ⟨y,hy,hyi,hyo,hyt⟩ := hv.full hn ha hb hj hs hz'
    refine ⟨(min_le_right _ _).trans (by linarith only [hvP,hs',hp,hvt]),hb',_,hy,
      by linarith,(hyo w hw').trans hvw,by linarith,?_⟩
    exact fun m hm ↦ (hyo m (hd' m hm).1).trans (hvo m hm)

end Cycle

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
