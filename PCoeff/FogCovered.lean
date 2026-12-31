module

public import PCoeff.FogEarlier
public import PCoeff.FogEnd

/-! # Joint placement of bounded-ratio primitive hits in the negligible set -/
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


theorem covered (D : Port p E J r) (h : Walk r l q) (hp : p.Valid) (hf : Start p)
    (ht : x ∈ raw (marked E J D.gap.val)) (hw : Widths D.start x Y) (hb : Widths l Y X)
    (L : End q w B C) (hd : 0 < spanLen C X)
    (hl : 2*spanLen C X < X w) (h₀ : ∀ i, 0 < height q v i)
    (hz : z ∈ cone p) (ha : ∀ i, spanLen C X ≤ Y i)
    (hr : 0 < R) (hm : ∀ i, Y i ≤ R*spanLen C X)
    (hs : height p z ⬝ᵥ x - value p x z (pole (D.start++l) w) (-spanLen C X) ≤
      u * (height p z ⬝ᵥ x)) (o : Fin k) :
    (x,z) ∈ dew p E J o R u := by
  have hh := earlier D.left h hp hf hw hb (L.jump X) hd hl
    (z:=undo D.start z) (by rwa [cancel D.left])
  rw [cancel D.left] at hh
  have he : undo D.start x = Y := by rw [(D.left.width_iff.mp hw).2,cancel' D.left]
  have ht' : height p z ⬝ᵥ x = height r (undo D.start z) ⬝ᵥ Y := by
    rw [(D.left.width_iff.mp hw).2,transport_area D.left hp]
  refine mem_iUnion.mpr ⟨⟨r,D.start,D.left⟩,mem_iUnion.mpr ⟨D,ht,?_⟩⟩
  rw [Dock.shift,he]
  refine L.locate h (D.left.valid hp) (hf.after D.left) hb hd hl h₀
    (undo_cone D.left hp hz) ha hr hm ?_ o
  rw [← ht']
  exact (sub_le_sub_left hh _).trans hs

end Strand

end Hinge

end Prism
end PMix.Fixed
