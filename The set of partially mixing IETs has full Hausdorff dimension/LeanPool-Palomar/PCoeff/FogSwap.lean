module

public import PCoeff.FogOpen
public import PCoeff.FogTip

/-! # A proper terminal reversed pair has empty suspension interior -/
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


theorem no_swap (hk : 3 ≤ k) (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (ht : Terminal p.top i) (hb : Terminal p.bottom j) (hu : After p.top j i)
    (hv : After p.bottom i j) : False := by
  apply nonflat hk ho i j
  intro z hz
  have ha := ht.total hp.1 (fun m ↦ (hp.2.2 m).1) z
  have hd := hb.total hp.2.1 (fun m ↦ (hp.2.2 m).2) z
  have hm : 0 ≤ position p.top z j := hz.1 j
  have hn : 0 ≤ -position p.bottom z i := hz.2 i
  linarith only [ha,hd,hm,hn,hu z,hv z]

theorem different (hp : p.Valid) (hz : ∀ j, 0 < height p z j)
    (ht : Terminal p.top i) (hb : Terminal p.bottom j) : i ≠ j := by
  rintro rfl
  have ha := ht.total hp.1 (fun m ↦ (hp.2.2 m).1) z
  have hd := hb.total hp.2.1 (fun m ↦ (hp.2.2 m).2) z
  have hm := hz i
  rw [height_eq,Suspend.up,dn] at hm
  linarith

end Strand

end Hinge

end Prism
end PMix.Fixed
