module

public import PCoeff.LineageMusic
public import PCoeff.LineageSignals
public import PMix.PhaseUpdate
public import PMix.PhaseTracks
public import PMix.PhaseMarked

/-! # Exact updates and compatibility along a marked path -/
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

open PMix.Twist PMix.Sectors PMix.Isolation


def integerStep (U : Atlas n) (l : Fin U.m) := product ℤ (U.path [l])

theorem cast_step (l : Fin U.m) :
    (U.integerStep l).map (Int.cast : ℤ → ℝ) = U.mat l := by
  have he : (U.integerStep l).map (Int.cast : ℤ → ℝ) = product ℝ (U.path [l]) :=
    Matrix.ext (cast_product _)
  rw [he,U.path_matrix]
  simp [multiply]

def advance (U : Atlas n) (l : Fin U.m) := Twist.shear (U.integerStep l)

theorem advance_cont (U : Atlas n) (l : Fin U.m) : Continuous (U.advance l) := shear_cont _

theorem advance_update (U : Atlas n) (ω : ℕ → Fin U.m) (j : ℕ) (t : ℝ) :
    U.advance (ω j) (record (U.roofAt ω j) t) = record (U.roofAt ω (j+1)) t := by
  rw [advance,shear_record,cast_step,roofAt,roofAt,one_height]

end PMix.Lineage.Atlas
end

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


include A in
theorem tracks_of_step (hz : (P.rows A 0).Sings (z 0))
    (h : ∀ j, z (j+1) = U.advance (P.pt j).val.2.2.1 (z j)) : P.Tracks z := by
  constructor
  · intro j
    induction j with
    | zero => exact hz.toTuned
    | succ j ih => rw [h]; exact shear_tuned _ ih
  intro j
  induction j with
  | zero =>
    intro a b hab
    rw [scale,inv_one,one_mul] at hab
    apply hz.respects
    rwa [rows,A.roof]
  | succ j ih =>
    rw [h,scale]
    apply shear_steers _ ih
    rw [cast_step,(P.edge j).2.1,inv_smul_smul₀ (A.ratio _).1.ne']

theorem tracks_quotient {w : ℕ → Book (n+2)} (hz : P.Tracks z) (hw : P.Tracks w) :
    P.Tracks (fun j ↦ quotient (z j) (w j)) :=
  ⟨fun j ↦ (hz.1 j).quotient (hw.1 j),fun j ↦ (hz.2 j).quotient (hw.2 j)⟩

end Path
end PMix.Lineage.Atlas
end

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

open PMix.Twist PMix.Sectors PMix.Isolation


variable {ρ σ : ProbabilityMeasure (Book (n+2))} {b : ℕ → ℕ} {M : ProbabilityMeasure ℝ}

def marked (U : Atlas n) (ω : ℕ → Fin U.m) (M : ProbabilityMeasure ℝ) (b : ℕ) :=
  M.map (record (U.roofAt ω b))

theorem tuned_limit (ht : Tendsto (marked U ω M ∘ b) atTop (𝓝 ρ)) :
    ∀ᵐ z ∂(ρ : Measure (Book (n+2))), Tuned z := by
  let E := {z : Book (n+2) | Tuned z}ᶜ
  have he : IsOpen E := tuned_closed.isOpen_compl
  change (ρ : Measure (Book (n+2))) E = 0
  by_contra hn
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht he
  obtain ⟨j,hj⟩ := (eventually_lt_of_lt_liminf ((pos_iff_ne_zero.mpr hn).trans_le h)).exists
  exact hj.ne' (tuned_map _ _)

theorem advance_marked (j : ℕ) :
    (marked U ω M j).map (U.advance (ω j)) = marked U ω M (j+1) := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((M : Measure ℝ).map (record (U.roofAt ω j))).map (U.advance (ω j)) =
    (M : Measure ℝ).map (record (U.roofAt ω (j+1)))
  rw [Measure.map_map (U.advance_cont _).measurable (record_continuous _).measurable]
  exact congrArg (M : Measure ℝ).map (funext (U.advance_update ω j))

theorem advance_limit (ht : Tendsto (marked U ω M ∘ b) atTop (𝓝 ρ))
    (hs : Tendsto (fun j ↦ marked U ω M (b j+1)) atTop (𝓝 σ))
    {l : Fin U.m} (hl : Tendsto (ω ∘ b) atTop (𝓝 l)) :
    ρ.map (U.advance l) = σ := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht (U.advance_cont l)
  refine tendsto_nhds_unique (h.congr' ?_) hs
  have he : ∀ᶠ j in atTop, ω (b j) = l := hl ((isOpen_discrete {l}).mem_nhds rfl)
  filter_upwards [he] with j hj
  dsimp only [Function.comp_apply]
  rw [← hj,advance_marked]

end PMix.Lineage.Atlas
end
