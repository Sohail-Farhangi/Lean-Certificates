module

public import PMix.HistoryPath
public import PMix.ZipObservations

/-! # One-step transport implies transport over every finite path -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip PMix.Sectors PMix.Observation

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)


abbrev rows (j : ℕ) := (A.layout (P.pt j)).rows

abbrev Law := ∀ j : ℕ, Measure (P.rows A j).Pair

def Transport (ν : P.Law A) :=
  ∀ j, MeasurePreserving
    (Return.pairMap (P.rows A j) (P.rows A (j+1)) (P.pt j).val.2.1) (ν (j+1)) (ν j)

theorem initial {ν : P.Law A} (h : P.Transport A ν) (j : ℕ) :
    MeasurePreserving (Return.pairMap (P.rows A 0) (P.rows A j) (P.scale j)) (ν j) (ν 0) := by
  induction j with
  | zero =>
    have he : Return.pairMap (P.rows A 0) (P.rows A 0) (P.scale 0) = id :=
      funext fun p ↦ Prod.ext (Return.unit _ p.1) (Return.unit _ p.2)
    rw [he]
    exact MeasurePreserving.id _
  | succ j ih =>
    have hh := ih.comp (h j)
    have he := Return.compose (P.rows A 0) (P.rows A j) (P.rows A (j+1))
      (P.from_start A j) (A.returns (P.edge j))
    have hcomp : Return.pairMap (P.rows A 0) (P.rows A j) (P.scale j) ∘
        Return.pairMap (P.rows A j) (P.rows A (j+1)) (P.pt j).val.2.1 =
        Return.pairMap (P.rows A 0) (P.rows A (j+1)) (P.scale (j+1)) :=
      funext fun p ↦ Prod.ext (he p.1) (he p.2)
    rw [hcomp] at hh
    exact hh

end Path
end PMix.Reversal.Atlas
