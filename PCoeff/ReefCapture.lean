module

public import PCoeff.ReefTall
public import PCoeff.ReefDecide

/-! # Capturing an arbitrary pair of tall broad terminals -/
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

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}

theorem pair_capture (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hx : Entrance T x z) (hz : z ∈ inlet T.row T.L)
    (hu : Gently T.toChanneled u) (hu' : u ∈ Ioc (0:ℝ) 1)
    (hf : Above T.row x z f (1-u)) (D : Port T.row T.L T.R q)
    (hD : x ∈ raw (marked T.L T.R D.gap.val)) (hw : Widths D.start x y)
    (hs : s = T.row.jump x ⬝ᵥ f) (hd : 0 < |s|) (hR : 0 ≤ R)
    (hb : 2*R*wallRate T*u < 1)
    (ht' : WindowCost q y (undo D.start z) |s| t R (wallRate T*u))
    (ho : TwinTall q y (undo D.start z) i j |s| R) : (x,z) ∈ cover T R u := by
  subst s
  have hc := undo_cone D.left T.standard.1 (source_base T.cut T.standard hx.tall).1
  have ha := area_normal T.cut T.standard hx.wide hx.tall
  rw [(D.left.width_iff.mp hw).2,transport_area D.left T.standard.1] at ha
  obtain ⟨⟨A,B,C,D₁,hL⟩,hh⟩ := ho.bound (D.left.valid T.standard.1) hc (D.left.width_iff.mp hw).1
    (hx.ahead D.left) ha.1 ha.2 hd hR hu'.1 hb ht' (row_costs hk hr hx hu'.1.le hf D.left hw rfl hd)
  have he := probe hk ht hr hx hu hf D.left hw false
  rcases hL.decide (Loch.Point.standard T.standard ⟨D.start,D.left⟩) hu' he
      (elevated (mul_nonneg (height_nn hc _) hd.le) ho.high₁ T)
      (elevated (mul_nonneg (height_nn hc _) hd.le) ho.high₂ T) hh with h|⟨m,n,X,hn,h⟩
  · exact .inl ⟨hx.wide,hz,f,hf,abs_pos.mp hd,q,D,hD,y,hw,i,j,h⟩
  exact .inr (Loch.capture D hD hw hu'.1 hn h)

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
