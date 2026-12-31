module

public import PCoeff.WardLock

/-! # The two possible types of protected marks along a backward path -/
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


def Sheltered (p : Rows (Fin k)) (x : Fin k → ℝ) (i w : Fin k) (d : ℝ) :=
  Wards p x i w d ∨ d ≤ x i ∧ d ≤ x w ∧ ∃ j, PairFan p i j w

theorem Sheltered.back (H : Sheltered q Y i w d) (h : Step p e q) (hp : p.Valid)
    (hs : WidthStep e x Y) : Sheltered p x i w d ∧ (faced e i w → d ≤ Y e.winner) := by
  rcases H with H|⟨hi,hw,j,L⟩
  · exact ⟨Or.inl (H.back h hp hs).1,(H.back h hp hs).2⟩
  rcases L.back h hp with ⟨hn,L'⟩|⟨hj,hn⟩
  · refine ⟨Or.inr ⟨hi.trans (width_le hs _),hw.trans (width_le hs _),j,L'⟩,fun _ ↦ ?_⟩
    rcases L.alternatives h with he|he|he
    · rwa [he]
    · rwa [he]
    exact (hn he.2.1).elim
  obtain ⟨ht,_,A,ha⟩ := ((L.alternatives h).resolve_left
    (fun h' ↦ L.ne (h'.symm.trans hj))).resolve_left (fun h' ↦ L.ne' (h'.symm.trans hj))
  exact ⟨Or.inl (L.lock h hp hs hw hi ht hj ha),fun hh ↦ (hn hh).elim⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
