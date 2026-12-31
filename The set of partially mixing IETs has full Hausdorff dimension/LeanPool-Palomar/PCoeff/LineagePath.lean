module

public import PCoeff.FabricPairs
public import PCoeff.LineageFrames
public import PMix.HistoryPath
public import PMix.HistoryTransport

/-! # Path scales and transport of the recorded joinings -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}


structure Path (U : Atlas n) (ω : ℕ → Fin U.m) where
  pt : ℕ → U.states ω
  edge : ∀ j, U.Link (pt j).val (pt (j+1)).val

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)


def scale : ℕ → ℝ
  | 0 => 1
  | j+1 => scale j * (P.pt j).val.2.1

theorem from_start (j : ℕ) :
    Turn (A.Frame (P.pt 0)) (A.Frame (P.pt j)) (P.scale j) := by
  induction j with
  | zero => exact Route.identity _
  | succ j ih => exact ih.comp (A.returns (P.edge j))

include A in
theorem tends : Tendsto P.scale atTop (𝓝 0) := by
  have hb (j : ℕ) : P.scale j ≤ ((2:ℝ)⁻¹)^j := by
    induction j with
    | zero => simp [scale]
    | succ j ih =>
      rw [scale,pow_succ]
      exact mul_le_mul ih (A.ratio (P.pt j)).2 (A.ratio (P.pt j)).1.le (by positivity)
  exact squeeze_zero (fun j ↦ (P.from_start A j).pos.le) hb
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))

end Path
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip PMix.Sectors PMix.Observation

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)


abbrev rows (j : ℕ) := A.Frame (P.pt j)

abbrev Law := ∀ j : ℕ, Measure (P.rows A j).Pair

def Transport (ν : P.Law A) :=
  ∀ j, MeasurePreserving
    (Route.pairMap (P.rows A j) (P.rows A (j+1)) (P.pt j).val.2.1) (ν (j+1)) (ν j)

theorem initial {ν : P.Law A} (h : P.Transport A ν) (j : ℕ) :
    MeasurePreserving (Route.pairMap (P.rows A 0) (P.rows A j) (P.scale j)) (ν j) (ν 0) := by
  induction j with
  | zero =>
    have he : Route.pairMap (P.rows A 0) (P.rows A 0) (P.scale 0) = id :=
      funext fun p ↦ Prod.ext (Route.unit _ p.1) (Route.unit _ p.2)
    rw [he]
    exact MeasurePreserving.id _
  | succ j ih =>
    have hh := ih.comp (h j)
    have he := Route.compose (P.rows A 0) (P.rows A j) (P.rows A (j+1))
      (P.from_start A j) (A.returns (P.edge j))
    have hcomp : Route.pairMap (P.rows A 0) (P.rows A j) (P.scale j) ∘
        Route.pairMap (P.rows A j) (P.rows A (j+1)) (P.pt j).val.2.1 =
        Route.pairMap (P.rows A 0) (P.rows A (j+1)) (P.scale (j+1)) :=
      funext fun p ↦ Prod.ext (he p.1) (he p.2)
    rw [hcomp] at hh
    exact hh

end Path
end PMix.Lineage.Atlas
end
