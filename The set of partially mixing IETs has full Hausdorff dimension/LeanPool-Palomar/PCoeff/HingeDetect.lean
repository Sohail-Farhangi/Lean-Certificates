module

public import PCoeff.HingeScale
public import PCoeff.HingeAbove

/-! # A packet visit is a long run and detects a genuine comparison -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}

open Prism.Hinge
variable {w : Fin k} {R δ : ℝ} {D E : Port r A J p}

open Prism
variable {B σ T : ℝ}


theorem picks_packet (C : Return.Cut r A J) (hs : Standard r)
    (L : Loop p i w) (hs' : Simple p) (hn : w ≠ j)
    (hd : 0 < d) (he : ∀ x ∈ slice J, ∀ o, b' ≤ x o)
    (hδ : 0 < δ) (h₁ : δ ≤ b') (h₂ : δ < b' * (Speed.length A)⁻¹ ^ 2)
    (h₃ : Real.exp R * δ ≤ d * (Speed.length A)⁻¹) (u : ℝ) :
    Picks r A J p i w R (packet p i j w d δ u) (observed (test r A J) u) := by
  rintro D ⟨x,z⟩ hx hz ha
  change x ∈ slice J at hx
  change z ∈ inlet r A at hz
  obtain ⟨y,hy,rfl⟩ := D.exit C hx ha.1
  have hw := D.widths C ha.1
  have hx' := slice_normal C hx
  have hh := (D.left.width_iff.mp hw).1 w
  obtain ⟨ha,h₀,ht,hi,hj,hg⟩ := ha
  refine ⟨Port.long_of C hs ha hz hd h₀ ht ?_,hz,D.block,y,hy,rfl,mem_test.mpr
    ⟨product ℝ D.start *ᵥ Order.atom w,?_,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₃ hh.le)
  · exact tower_short C hs D.left D.right D.form hy hw (he y hy i) hi h₂
  apply loop_above C hs L D.left hw hz hs' hn hj _ hg
  intro m
  have hb : undo D.start (widthMap D.block y) w ≤ 1 := (Edge.width_mono hw w).trans
    ((Finset.single_le_sum (fun b _ ↦ (hx'.1 b).le) (Finset.mem_univ w)).trans_eq hx'.2)
  exact hi.trans ((mul_le_of_le_one_right hδ.le hb).trans (h₁.trans (he _ hx m)))

end Dock
end PMix.Fixed
