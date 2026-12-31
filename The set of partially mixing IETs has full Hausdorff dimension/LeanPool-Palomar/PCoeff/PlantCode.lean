module

public import PCoeff.PlantTest
public import PCoeff.PlantExpand
public import PCoeff.DecodeMeas
public import PCoeff.Future

/-! # Reading a prescribed tape in a width chart -/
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

open Radial.Plant Radial.Site Radial.Charts
variable {ι : Type} [Fintype ι] {p₀ ε : ℝ} (F : Free (gauge C M) p₀ ι)
  (S : ℕ → Option (Bundle (Gaps r A J))) {E : List ι → ℕ → List ι → Prop}


def output (ω : ℕ → ι) := C.br.code (expand F S ω)

theorem output_tile (ω : ℕ → ι) (n : ℕ) :
    output C M F S ω ∈ tile (beginWord (sites F S) n
      (restriction _ n (choices F S ω))) := by
  rw [C.tile_eq,begin_eq]
  exact C.br.code_mem (expand F S ω) _

theorem output_meas [MeasurableSpace ι] [MeasurableSingletonClass ι] :
    Measurable (output C M F S) := by
  obtain ⟨_,_,hd,hb,h⟩ := front_rate C
  exact (C.br.measurable_code h hd hb).comp (expand_meas F S)

end Return

end PMix.Fixed
