module
public import Szemeredi.GraphFactor
public import Szemeredi.GraphGenerator

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

open MeasurableSpace
/-! # A countable set of tests for an arbitrary stationary factor -/

variable {X : Type*} {d : MeasurableSpace X} [m : MeasurableSpace X] {μ : Measure X}

theorem Q_eq_self (hd : d ≤ m) (x : H μ) (hx : AEStronglyMeasurable[d] x μ) :
    Q hd x = x := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  have hm : AEStronglyMeasurable[d] (Q hd x - x : H μ) μ :=
    ((Q_base hd x).sub hx).congr (Lp.coeFn_sub _ _).symm
  rw [← real_inner_self_eq_norm_sq,inner_sub_left]
  exact sub_eq_zero.mpr (inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hd x _ hm)

variable [CountablyGenerated X]

def testing (X : Type*) [MeasurableSpace X] [CountablyGenerated X] (s : Finset ℕ) :=
  ⋂ i ∈ s, natGeneratingSequence X i

theorem testing_gen (X : Type*) [m : MeasurableSpace X] [CountablyGenerated X] :
    Generator (range (testing X)) := by
  refine ⟨le_antisymm ?_ ?_,?_,⟨∅,by simp [testing]⟩⟩
  · conv_lhs => rw [← generateFrom_natGeneratingSequence X]
    apply generateFrom_le
    rintro _ ⟨i,rfl⟩
    exact measurableSet_generateFrom ⟨{i},by simp [testing]⟩
  · apply generateFrom_le
    rintro _ ⟨s,rfl⟩
    exact MeasurableSet.biInter (Finset.countable_toSet s)
      fun i _ => measurableSet_natGeneratingSequence i
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    refine ⟨s ∪ t,?_⟩
    ext x
    simp [testing,or_imp,forall_and]

namespace Joining
variable {ρ : ProbabilityMeasure X} (D : Joining ρ ρ)

abbrev Labels := Finset ℕ → ℝ

def label (x : X) : Labels := fun s =>
  D.op (mark ρ ((testing_gen X).meas (mem_range_self s))) x

theorem label_meas (hi : ∀ x, D.op (D.op x) = D.op x) :
    Measurable[D.factor] D.label := by
  have h (s : Finset ℕ) : Measurable[D.factor] (fun x => D.label x s) :=
    (D.fixed_meas _).mp (hi _)
  let : MeasurableSpace X := D.factor
  exact Measurable.of_eval h

theorem label_complete (hd : d ≤ m) (hl : Measurable[d] D.label) :
    (Q hd).comp D.op = D.op := by
  apply (testing_gen X).ext
  rintro _ ⟨s,rfl⟩
  have h : Measurable[d] (fun x => D.label x s) := (measurable_pi_apply s).comp hl
  apply Q_eq_self hd
  exact h.stronglyMeasurable.aestronglyMeasurable

theorem label_projection
    (hd : d ≤ D.factor) (hl : Measurable[d] D.label) :
    D.op = Q (hd.trans D.factor_le) := by
  have hs := D.label_complete (hd.trans D.factor_le) hl
  apply ContinuousLinearMap.ext
  intro x
  have hq : Q (hd.trans D.factor_le) (D.op x) = D.op x := DFunLike.congr_fun hs x
  apply ext_inner_right ℝ
  intro y
  rw [← hq]
  have ht : ⟪Q (hd.trans D.factor_le) (D.op x),y⟫ =
      ⟪D.op x,Q (hd.trans D.factor_le) y⟫ := inner_condExpL2_left_eq_right (𝕜 := ℝ) (hd.trans D.factor_le)
  have hv : ⟪Q (hd.trans D.factor_le) x,y⟫ =
      ⟪x,Q (hd.trans D.factor_le) y⟫ := inner_condExpL2_left_eq_right (𝕜 := ℝ) (hd.trans D.factor_le)
  rw [ht,hv]
  exact D.pair_fixed _ _ ((D.fixed_aestrong _).mpr ((Q_base (hd.trans D.factor_le) y).mono hd))

end Joining
end Szemeredi.Graph
