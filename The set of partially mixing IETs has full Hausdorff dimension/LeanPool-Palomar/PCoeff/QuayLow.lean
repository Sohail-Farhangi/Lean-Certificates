module

public import PCoeff.QuayGlint

/-! # Low posts even after a single win -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}

namespace Loch
variable {I F Z H₀ : Finset (Fin k)} {b₀ B₀ : ℝ}

namespace Point
variable {B₁ B₂ : List (Fin k)}

open Defect.Riding.Sea.Shoal
variable {D₁ : List (Fin k)}

namespace Wharf
variable (hwf : Wharf p i j A B C D₁)
include hwf




theorem glint_small_column (he : Glint p q i j C x z y v R s u)
    (hh : Sloped p i j C.toFinset x z R u)
    (hn : n ∈ C.toFinset \ A.toFinset)
    (hmax : ∀ m ∈ C.toFinset \ A.toFinset,
      grade p i j C.toFinset x z R m ≤ grade p i j C.toFinset x z R n)
    (hm : m ∈ B) (hc : m ∈ C.toFinset) :
    |v m| ≤ height p z n ∧ position p.top v m ≤ height p z n := by
  obtain ⟨h₁,_⟩ := Finset.mem_sdiff.mp hn
  have ha := hwf.right.1 hc
  have hb := hwf.right.1 h₁
  have hv := hmax _ (Finset.mem_sdiff.mpr ⟨hc,(hwf.gap hm).2⟩)
  simp only [grade,ite_eq_left ha,ite_eq_left hb,ite_eq_left h₁,ite_eq_left hc] at hv
  have ht : height p z m ≤ height p z n :=
    le_of_mul_le_mul_left (le_of_mul_le_mul_right
      ((div_le_div_iff_of_pos_right hh.area).mp hv) (hh.width i)) (zero_lt_one.trans_le hh.unit)
  have hm' := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
  rw [← he.top]
  exact ⟨(by rw [he.same' m hm']; exact hh.post _ ha : |v m| ≤ height p z m).trans ht,
    ((le_abs_self _).trans (prefix_le he.cone m).1).trans ((he.sameH _ hc).trans_le ht)⟩


end Wharf
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
