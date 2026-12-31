module

public import PCoeff.LineagePath
public import PCoeff.LineageUnique
public import PCoeff.LineageRecurrent
public import PCoeff.FabricSeams
public import PCoeff.FabricPhases
public import PMix.PhasePath

/-! # Rescaling on the quotient by all roof relations -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


open PMix.Twist PMix.Sectors
variable {z : ℕ → Book (n+2)}


def Tracks (z : ℕ → Book (n+2)) :=
  (∀ j, Tuned (z j)) ∧ ∀ j, Steers (P.pt 0).val.1.2 (P.pt j).val.1.2 (P.scale j) (z 0) (z j)


theorem sings (hz : P.Tracks z) (j : ℕ) : (P.rows A j).Sings (z j) := by
  refine ⟨hz.1 j,?_⟩
  intro a b he
  rw [rows,A.roof] at he
  have hs := hz.2 j 0 (a-b) (by rw [map_zero,map_sub,he,sub_self,mul_zero])
  have hh := (hz.1 j).add (a-b) b
  rw [sub_add_cancel,← hs,(hz.1 0).zero,one_mul] at hh
  exact hh

theorem steers (hz : P.Tracks z) (j : ℕ) :
    Steers (P.rows A 0).r (P.rows A j).r (P.scale j) (z 0) (z j) := by
  rw [rows,rows,A.roof,A.roof]
  exact hz.2 j

def voices (z : ℕ → Book (n+2)) (j : ℕ) :=
  (P.from_start A j).rewind (P.rows A 0) (P.rows A j) (z j)

def gauges (z : ℕ → Book (n+2)) (j : ℕ) :=
  (P.from_start A j).initialPhase (P.rows A 0) (P.rows A j) (z 0)

theorem rescaling (hz : P.Tracks z) :
    Rescaling (P.rows A 0).area (P.rows A 0).V ((P.rows A 0).voice (z 0))
      (P.voices A z) (P.gauges A z) where
  old := ((P.rows A 0).voiced (P.sings A hz 0)).unit
  new j := (P.from_start A j).rewind_phase _ _ (hz.1 j)
  gauge j := (P.from_start A j).initial_phase _ _ (hz.1 0)
  comm j := (P.from_start A j).transfer_old _ _ (P.steers A hz j) (hz.1 0)
  thin t := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    have h₀ : Tendsto (fun j ↦ |P.scale j*t|) atTop (𝓝 0) := by
      simpa only [zero_mul,abs_zero] using ((P.tends A).mul_const t).abs
    filter_upwards [h₀.eventually (gt_mem_nhds (mul_pos (half_pos hε) A.reg.rich.pos))]
      with j hj
    rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg,voices,
      (P.from_start A j).seam_mass _ _ (hz.1 j)]
    have : IsProbabilityMeasure (P.rows A j).area := A.probability _
    exact ((P.rows A j).short_seams (P.sings A hz j) (by rw [rows,A.roof]; exact A.lower_roof _) (half_pos hε)
      (le_of_lt hj)).trans_lt (half_lt_self hε)

end Path
end PMix.Lineage.Atlas
end
