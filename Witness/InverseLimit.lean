module
public import Witness.Clock
public import Witness.Rotor
public import Mathlib.Topology.Instances.ZMod

/-! The actual inverse limit of finite cyclic groups, endowed with
normalized Haar measure. A period may repeat and the first period
may equal one. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter Set MeasurableSpace

structure Periods where
  P : ℕ → ℕ
  positive : ∀ i, 0 < P i
  grows : Tendsto P atTop atTop
  divides : ∀ {i j}, i ≤ j → P i ∣ P j

namespace Periods
variable (D : Periods)

instance nonzero (i : ℕ) : NeZero (D.P i) := ⟨(D.positive i).ne'⟩

abbrev Ambient := ∀ i : ℕ, ZMod (D.P i)

def reduce {i j : ℕ} (h : i ≤ j) := ZMod.castHom (D.divides h) (ZMod (D.P i))

def group : AddSubgroup D.Ambient where
  carrier := {x | ∀ i j (h : i ≤ j), D.reduce h (x j) = x i}
  zero_mem' _ _ _ := map_zero _
  add_mem' {_ _} ha hb i j h := (map_add _ _ _).trans (congrArg₂ (· + ·) (ha i j h) (hb i j h))
  neg_mem' {_} ha i j h := (map_neg _ _).trans (congrArg Neg.neg (ha i j h))

abbrev Limit := ↥D.group

theorem closed : IsClosed (D.group : Set D.Ambient) := by
  change IsClosed {x : D.Ambient | ∀ i j (h : i ≤ j), D.reduce h (x j) = x i}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
    isClosed_eq ((continuous_of_discreteTopology (f := D.reduce h)).comp (continuous_apply j))
      (continuous_apply i)

instance compact : CompactSpace D.Limit := isCompact_iff_compactSpace.mp D.closed.isCompact

def unit : D.Limit := ⟨fun _ => 1,fun _ _ _ => map_one _⟩

def haar : Measure D.Limit := Measure.addHaarMeasure ⊤

instance haar_prob : IsProbabilityMeasure D.haar where
  measure_univ := Measure.addHaarMeasure_self (K₀ := ⊤)

instance haar_inv : D.haar.IsAddLeftInvariant := by unfold haar; infer_instance

instance meas_add : MeasurableAdd₂ D.Limit := by
  constructor
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro i
  exact (((measurable_pi_apply i).comp measurable_subtype_coe).comp measurable_fst).add
    (((measurable_pi_apply i).comp measurable_subtype_coe).comp measurable_snd)

def addingOne : Dyn D.Limit := Torus.rotation D.haar D.unit

def read (i : ℕ) (x : D.Limit) := (x.val i).val

theorem read_meas (i : ℕ) : Measurable (D.read i) :=
  (Measurable.of_discrete (f := ZMod.val)).comp
    ((measurable_pi_apply i).comp measurable_subtype_coe)

theorem generates :
    (inferInstance : MeasurableSpace D.Limit) =
      generateFrom {A | ∃ i, ∃ B : Set ℕ, A = D.read i ⁻¹' B} := by
  let F := {A | ∃ i, ∃ B : Set ℕ, A = D.read i ⁻¹' B}
  apply le_antisymm
  · suffices h : @Measurable D.Limit D.Ambient (generateFrom F) _
        (fun x => x.val) from h.comap_le
    let _ : MeasurableSpace D.Limit := generateFrom F
    apply measurable_pi_iff.mpr
    intro i B _
    apply measurableSet_generateFrom
    refine ⟨i, (fun n : ℕ => (n : ZMod (D.P i))) ⁻¹' B,?_⟩
    ext x
    simp only [Set.mem_preimage,read,ZMod.natCast_zmod_val]
  · apply generateFrom_le
    rintro _ ⟨i,B,rfl⟩
    exact (Set.to_countable B).measurableSet.preimage (D.read_meas i)

/-- No invariant-measure or recurrence assumptions: every chain
of positive, unbounded, successively dividing periods is allowed. -/
def clock : Clock D.Limit where
  R := D.addingOne
  P := D.P
  positive := D.positive
  grows := D.grows
  divides := D.divides
  read := D.read
  measurable := D.read_meas
  bound _ x := ZMod.val_lt _
  compatible {i j} h x := by
    have he : D.reduce h (x.val j) = x.val i := x.property i j h
    rw [read,read,← he,reduce,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
  rotates i x := by
    rw [addingOne,Torus.rotate]
    change (1 + x.val i).val = ((x.val i).val + 1) % D.P i
    rw [add_comm,ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.add_mod_mod]
  generates := D.generates

theorem clock_step (x : D.Limit) : D.clock.R.act step x = D.unit + x :=
  Torus.rotate D.haar D.unit x

end Periods
end Witness
