module

public import PCoeff.MistPair
public import PCoeff.MistStill

/-! # An untruncated winner preserves each prefix mass -/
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
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}


theorem empty_mass (h : d ≤ 0) (A : List (Fin k)) (x : Fin k → ℝ) (i : Fin k) (G : Set ℝ) :
    headMass G A x i d = 0 := by
  rw [headMass_eq,Set.Ico_eq_empty_of_le
    (add_le_of_nonpos_right ((min_le_right _ _).trans h)),share,inter_empty,measureReal_empty]

theorem wave_zero (h : d ≤ Y e.winner) (r : Rows (Fin k)) (G : Set ℝ) :
    wave r e Y d G = 0 := empty_mass (sub_nonpos.mpr h) ..

theorem Copies.both (hc : Copies p e x Y d G) (he : Step p e r) (hp : p.Valid)
    (hs : WidthStep e x Y) (hg : MeasurableSet G) (ht : d ≤ Y e.winner) (i : Fin k) :
    headMass G p.top x i d = headMass G r.top Y i d ∧
      headMass G p.bottom x i d = headMass G r.bottom Y i d := by
  have ha := hc.still (he.cuts hp hs) hs i
  have hb := hc.pair he hp hs hg i
  simp only [wave_zero ht,ite_self,add_zero,sub_zero] at hb
  cases H : e.side
  · rw [H] at ha hb
    exact ⟨ha,hb⟩
  rw [H] at ha hb
  exact ⟨hb,ha⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
