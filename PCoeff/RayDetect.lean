module

public import PCoeff.RayAbove
public import PCoeff.RaySignal
public import PCoeff.HingeDetect

/-! # A separated anchor meets the full one-gap observation test -/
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

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Anchor
variable (h : Anchor p)

open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))} {D : Port p E J h.chart.val}


theorem detects (D : Port p E J h.chart.val) (K : Return.Cut p E J) (hs : Standard p)
    (hr : Solitary p) (he : ∀ x ∈ slice J, ∀ o, b ≤ x o)
    (hδ : 0 < δ) (h₁ : δ ≤ b) (h₂ : δ < b * (Speed.length E)⁻¹ ^ 2)
    (hx : x ∈ slice J) (hz : z ∈ inlet p E) (ha : (x,z) ∈ D.event (h.lower δ Q u)) :
    (x,z) ∈ observed (test p E J) u := by
  obtain ⟨y,hy,rfl⟩ := D.exit K hx ha.1
  have hw := D.widths K ha.1
  have hx' := slice_normal K hx
  have hi : undo D.start (widthMap D.block y) h.i ≤
      δ * undo D.start (widthMap D.block y) h.w := ha.2.1.2.2.2
  refine ⟨hz,D.block,y,hy,rfl,mem_test.mpr ⟨product ℝ D.start *ᵥ Order.atom h.w,?_,?_⟩⟩
  · exact tower_short K hs D.left D.right D.form hy hw (he y hy h.i) hi h₂
  have hh := inlet_source hz
  have hc := (source_base K hs hh).1
  have ht (i) : 0 < height p z i := (fee_pos K).trans_le (source_floor K hs hh i)
  have hf : Start p := ⟨p,z,hs,hr,reach_self _,ht⟩
  have hv := ray_above h.fan D.left hs.1 hf hw (z:=undo D.start z)
    (fun i ↦ (ht i).trans_le (height_mono D.left hs.1 hc i))
    (by rwa [cancel D.left]) ha.2.1.1
  rw [cancel D.left] at hv
  rw [show Order.atom h.w = Pi.single h.w (1:ℝ) from
    (atom_vec h.w).symm.trans (Traverse.Region.vector_one h.w)]
  apply hv
  intro m
  have hb : undo D.start (widthMap D.block y) h.w ≤ 1 := (Edge.width_mono hw h.w).trans
    ((Finset.single_le_sum (fun b _ ↦ (hx'.1 b).le) (Finset.mem_univ h.w)).trans_eq hx'.2)
  exact hi.trans ((mul_le_of_le_one_right hδ.le hb).trans (h₁.trans (he _ hx m)))

end Anchor

end Strand

end Hinge

end Prism
end PMix.Fixed
