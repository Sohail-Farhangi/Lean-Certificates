module

public import PCoeff.BayCapture

/-! # Consequences of missing the uniform cover at every cut of the return -/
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


def Unseen (T : Shining π) (x z f : Space k) (R u : ℝ) :=
  let d := |T.row.jump x ⬝ᵥ f|
  ∀ q (D : Port T.row T.L T.R q), x ∈ raw (marked T.L T.R D.gap.val) →
    ∀ y, Widths D.start x y →
    (∀ i j, ¬ Facing q y (undo D.start z) i j d (levy T R) u) ∧
    (∀ t, WindowCost q y (undo D.start z) d t R (wallRate T*u) →
      ¬ Turns q y (undo D.start z) d R ∧
      ∀ i j, ¬ SquareEnd q y (undo D.start z) i j d R)

def leftOver (T : Shining π) (a R u : ℝ) :=
  {y : Space k × Space k | y.2 ∈ inlet T.row T.L ∧
    ∃ H : Block T.row T.L T.R 1, ∃ x ∈ slice T.R, widthMap H x = y.1 ∧
    ∃ f, Wins H u x y.2 f ∧ a ≤ |T.row.jump y.1 ⬝ᵥ f| * (height T.row y.2 ⬝ᵥ f) ∧
      Pin H x y.2 f a ∧ Unseen T y.1 y.2 f R u}

theorem unseen (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hx : Entrance T x z) (hz : z ∈ inlet T.row T.L)
    (hu : Gently T.toChanneled u) (hu' : u ∈ Ioc (0:ℝ) 1)
    (hf : Above T.row x z f (1-u)) (hd : 0 < |T.row.jump x ⬝ᵥ f|) (hR : 0 ≤ R)
    (hb : 2*R*wallRate T*u < 1) (hn : (x,z) ∉ cover T R u) :
    Unseen T x z f R u := by
  intro q D hD y hw
  have he : ∀ i j, ¬ Facing q y (undo D.start z) i j |T.row.jump x ⬝ᵥ f| (levy T R) u :=
    fun i j hh ↦ hn (.inl ⟨hx.wide,hz,f,hf,abs_pos.mp hd,q,D,hD,y,hw,i,j,hh⟩)
  refine ⟨he,fun t hl ↦ ⟨fun ho ↦ hn (capture hk ht hr hx hz hu hu' hf D hD hw
    rfl hd hR hb hl ho),?_⟩⟩
  intro i j hh
  have hA := (area_normal T.cut T.standard hx.wide hx.tall).2
  rw [(D.left.width_iff.mp hw).2,transport_area D.left T.standard.1] at hA
  exact he i j (hh.facing (D.left.valid T.standard.1) hd hR hu'.1 (D.left.width_iff.mp hw).1
    (undo_cone D.left T.standard.1 (source_base T.cut T.standard hx.tall).1) hA
    (row_costs hk hr hx hu'.1.le hf D.left hw rfl hd) hl hb)

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
