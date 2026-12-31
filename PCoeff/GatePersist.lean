module

public import PCoeff.GateFeather
public import PCoeff.AxisTerminal

/-! # Almost-everywhere persistence of the geometric conditions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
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

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


namespace Ray
variable (r : Ray K η)
include r


open Defect.Riding.Ports

theorem signal (p : Rows (Fin k)) (L : End q P.win B C) (hδ : 0 < δ) :
    ∀ᵐ y : Joint k ∂volume, ∀ᶠ u in 𝓝[>] (0:ℝ),
      let a := P.chart (Axis.width η u) (Axis.tilt K η u) y
      a ∈ Axis.strip q P.win (Axis.key q P.win C) u →
        Light q P.win C δ a.1 a.2 ∧
          CleanWidths p P.win (speedAt u) (Hazard.thin u) a.1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (r.clean P p),
    Measure.quasiMeasurePreserving_snd.ae (generic_sums P)] with y hg hz
  by_cases hx : ∀ m, 0 < y.1 m
  · filter_upwards [hg,r.light L hδ hx hz] with u hclean hl
    let X := edgeX P K η y.1 u
    let Z := edgeZ P K η y.2 u
    rintro _ ⟨⟨hp,hz'⟩,⟨⟨⟨hs,hd,hw,_,hloss⟩,_⟩,_⟩⟩
    change 0 < spanLen C X at hd
    change 2*spanLen C X < X P.win at hw
    have hn : C ≠ [] := by intro h; simp [h,spanLen] at hd
    have T : Deal q X Z P.win B C (u*(height q Z ⬝ᵥ X)) :=
      ⟨L,hp,interior_subset hz',by linarith only [hd,hw],hloss⟩
    have ht := T.pin hn hs
    rw [show Z P.win = y.2 P.win from P.lift_win ..] at ht
    exact ⟨hl hs ht,hclean hp⟩
  filter_upwards [unit_small] with u hu _ ha
  exact (hx (r.base P hu.1 ha.1.1)).elim

end Ray

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
