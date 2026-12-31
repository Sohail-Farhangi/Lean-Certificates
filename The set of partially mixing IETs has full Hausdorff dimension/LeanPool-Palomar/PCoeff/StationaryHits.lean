module

public import PCoeff.FirstMass

/-! # Stationary frequencies from the ambiguity estimate alone -/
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

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}

open Sector
variable {U V : Set (Space k)}

open Rare
variable {b : ℝ} {w : Block r A J n}

variable (H : Detector r A J) {u ρ κ : ℝ}


include hc in
theorem stationary_hits (V : Volumes (tapeLaw r A J) (gauge C M) (window C hs H))
    (D : Data (gauge C M) (window C hs H)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i : ℕ,
      (tapeLaw r A J).real {ξ | (window C hs H u).hit ξ i} = firstMass C hs H u := by
  have := law_one C hs
  have := tape_one C hs hc
  filter_upwards [V.ambiguity D] with u hu i
  have ht := mark_limit (μ:=tapeLaw r A J) (W:=window C hs H u) id i D.decay_mem
    (fun j ↦ hu j i)
  have hh := mark_limit (μ:=pairedLaw r A J) (W:=window C hs H u) (decode r A J) 0 D.decay_mem
    (fun j ↦ (ambig_same C hs hc H u j).symm.trans_le (hu j 0))
  exact tendsto_nhds_unique ht (hh.congr' (Eventually.of_forall fun j ↦
    (mark_same C hs hc H u j i).symm))

end Return

end PMix.Fixed
