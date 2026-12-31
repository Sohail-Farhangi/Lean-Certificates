module

public import PCoeff.ChartWords
public import PMix.BundleBase

/-! # Continuity of the polynomial for each fixed sign -/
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

open PMix.Fixed.Clock
variable {d : ℝ}

open Edge PMix.Fixed.Clock.Score
variable {B u b : ℝ} {f : Space k} {w : Block r A J n}

open PMix.Fixed.Order
variable {g : Gaps r A J} {H : Block r A J 1} {i j : Fin k}


variable (hb : Bent r) (hw : Swept r A)
open Traverse
variable {x' y' : Space k} {ε ρ : ℝ} {o : Fin k}


open PMix.Fixed.Mosaic

open scoped Classical


open PMix.Reversal.Figure

theorem edge_cont (w i j : Fin k) : Continuous (fun x ↦ edgeWidth w x i j) := by
  unfold edgeWidth
  by_cases hi : i = w <;> by_cases hj : j = w <;> simp [hi,hj] <;> fun_prop

theorem points_cont (r : Rows (Fin k)) (f : Space k) (l : List (Arrow (Fin k)))
    (neg : Prop) (w : Fin k) :
    Continuous (fun z : Space k × Space k ↦ Tiles.points r f l neg w z.1 z.2) := by
  unfold Tiles.points Tiles.pieces Tiles.rate dn Suspend.up
  have hc (i j : Fin k) : Continuous (fun z : Space k × Space k ↦ edgeWidth w z.1 i j) :=
    (edge_cont w i j).comp continuous_fst
  have ht (i) : Continuous (fun z : Space k × Space k ↦ position r.top z.2 i) :=
    (position_cont _ _).comp continuous_snd
  have hb (i) : Continuous (fun z : Space k × Space k ↦ position r.bottom z.2 i) :=
    (position_cont _ _).comp continuous_snd
  fun_prop

theorem offset_cont (r : Rows (Fin k)) (f : Space k) :
    Continuous (fun x : Space k ↦ r.jump x ⬝ᵥ f) := by
  rw [show (fun x : Space k ↦ r.jump x ⬝ᵥ f) = (fun x ↦ -(row r x ⬝ᵥ f)) by
    ext x; change _ = -(height r x ⬝ᵥ _); rw [height_jump,neg_dotProduct,neg_neg]]
  have := (row r).continuous_of_finiteDimensional
  unfold dotProduct
  fun_prop

end Return
end PMix.Fixed
