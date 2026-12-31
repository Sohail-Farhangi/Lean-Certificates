module

public import PCoeff.GuardPR
public import PCoeff.PlantCode

/-! # Every expanded output has a consistent induced itinerary -/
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


variable (ξ : ℕ → Gaps r A J)

def atStage (n : ℕ) := C.br.code (fun j ↦ ξ (n+j))

theorem code_travel : Travel r A J ξ (atStage C ξ) := by
  refine ⟨fun n ↦ C.br.code_mem_base _,fun n ↦ ?_⟩
  obtain ⟨_,_,hD,hb,h⟩ := front_rate C
  unfold atStage
  rw [C.br.code_step h hD hb (fun j ↦ ξ (n+j))]
  have he : (fun j : ℕ ↦ ξ (n+(j+1))) = fun j : ℕ ↦ ξ (n+1+j) := by
    funext j; congr 1; omega
  rw [he]
  rfl

theorem code_zero : atStage C ξ 0 = C.br.code ξ := by simp [atStage]

end Return

end PMix.Fixed
