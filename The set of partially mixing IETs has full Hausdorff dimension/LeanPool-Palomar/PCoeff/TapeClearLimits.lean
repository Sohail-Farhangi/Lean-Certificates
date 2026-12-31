module

public import PCoeff.TapeClear
public import PCoeff.BedClassify

/-! # All limiting histories of a sparse insertion miss the window -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}

open Radial.Plant Beds
variable {a₀ : ℝ} {Y Z : ℤ → Bundle (Gaps r A J)} (H : Detector r A J)


variable (b : Bundle (Gaps r A J)) (W : ℤ → Bundle (Gaps r A J))
    {Q D₀ : ℕ → ℕ} {R₀ : Set (ℕ × ℕ)} {f : ℕ → Bundle (Gaps r A J)}
    (T : Layout (Beds.length Q) δ N D₀ R₀)

include T in
theorem clear_limits (hb : b ∈ Plant.safe (window C hs H a₀))
    (hy : ∀ i, i ≠ 0 → W i ∈ Plant.safe (window C hs H a₀))
    (hw : Clear C hs H a₀ W) (hf : ∀ i, f i ∈ Plant.safe (window C hs H a₀))
    {v₀ : ℕ → ℕ} (hz : LimitAt (place b W Q D₀ R₀ f) v₀ Z) :
    Clear C hs H a₀ Z := by
  rcases classify b W T hb hy hf hz with h|⟨s,h⟩
  · exact unroll_safe C hs H h
  have he : Z = fun t ↦ W (-s+t) := funext fun t ↦
    (h t).trans (congrArg W (by omega))
  rw [he]
  exact unroll_clear_move C hs H hw _

end Return

end PMix.Fixed
