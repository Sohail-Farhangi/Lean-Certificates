module

public import PMix.PhaseVoice
public import PMix.SlidePair
public import PMix.OrbitDensity

/-! # Ergodicity of the diagonal rational flow -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}

open PMix.Components


theorem rat_erg [IsProbabilityMeasure ν] (hm : ∀ t, MeasurePreserving (C.V.together.move t) ν ν)
    (he : ErgodicLaw (action C.V.together) ν) :
    ErgodicLaw (fun q : ℚ ↦ action C.V.together (q:ℝ)) ν := by
  apply extreme (fun q : ℚ ↦ hm q)
  intro s _ ht
  have h := C.pair_of_rat ht
  ext E hE
  have hd := limit_mass h hE (ae_restrict_of_ae (he.density hm hE))
  rw [measureReal_restrict_apply_univ] at hd
  rw [Measure.smul_apply,smul_eq_mul]
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) |>.mp
  rw [ENNReal.toReal_mul]
  exact hd

end PMix.Sectors.Board.Rows
