module

public import PCoeff.DeckParse
public import PCoeff.ReturnGauge
public import PCoeff.TileCover

/-! # Open width cylinders and disjointness before normalization -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}

namespace Pack
open PMix.Rauzy Return
variable {k : ℕ} {r : Rows (Fin k)} {A J : List (Arrow (Fin k))}
  (D : Pack G C ρ n ι η) (P : Return.Cut r A J)
  {b : ℝ} {V : Margin r A J b}


def cone {m : ℕ} (w : Block r A J m) := raw (spell w ++ J)

include P
theorem cone_open (w : Block r A J m) : IsOpen (cone w) :=
  ((P.loop w).append P.right).raw_open

theorem cone_normal [NeZero k] {w : Block r A J m} {x : Fin k → ℝ} (hx : x ∈ cone w) :
    PMix.SectionMap.normalize x ∈ tile w := by
  have hp := (((P.loop w).append P.right).mem_raw.mp hx).choose_spec.positive
  have ht : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hp i) Finset.univ_nonempty
  exact ⟨raw_smul hx (inv_pos.mpr ht),normalized_to_simplex (pos_normalized hp)⟩

theorem cone_disjoint {v w : Block r A J m} (hne : v ≠ w) :
    Disjoint (cone v) (cone w) := by
  have : NeZero k := P.ne
  exact Set.disjoint_left.mpr fun _ hv hw ↦ Set.disjoint_left.mp (P.disjoint m hne)
    (cone_normal P hv) (cone_normal P hw)

end Pack
end Deck

end PMix.Fixed
