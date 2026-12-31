module

public import PCoeff.LineageGap
public import PMix.ReelBase
public import PMix.ReelPair
public import PMix.ReelBij
public import PMix.ReelBorel

/-! # Borel spaces of pair recordings and exact rescaling -/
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


structure Reel (A : U.Admitted ω D δ) (Y : Type*) [MeasurableSpace Y] where
  step : Y ≃ᵐ Y
  state : Y → U.states ω
  meas : Measurable state
  link : ∀ y, U.Link (state y).val (state (step y)).val

namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

def frames : Set (Y × Graph) :=
  {x | (A.Frame (B.state x.1)).snapshot ((A.Frame (B.state x.1)).snapBack x.2) = x.2}

theorem frames_meas : MeasurableSet B.frames :=
  measurableSet_eq_fun ((A.canopy (B.meas.comp measurable_fst)).watch measurable_snd) measurable_snd

abbrev Space := ↥B.frames

instance borel [StandardBorelSpace Y] : StandardBorelSpace B.Space :=
  B.frames_meas.standardBorel

def key (x : B.Space) : Y := x.val.1
def view (x : B.Space) : Graph := x.val.2
def chart (x : B.Space) := B.state (B.key x)

theorem mkey : Measurable B.key := measurable_subtype_coe.fst
theorem mview : Measurable B.view := measurable_subtype_coe.snd
theorem mchart : Measurable B.chart := B.meas.comp B.mkey

def atKey (y : Y) (p : (A.Frame (B.state y)).Pair) : B.Space :=
  ⟨(y,(A.Frame (B.state y)).snapshot p),by
    change (A.Frame (B.state y)).snapshot ((A.Frame (B.state y)).snapBack
      ((A.Frame (B.state y)).snapshot p)) = _
    rw [Sheet.decode_snap]⟩

theorem snap (x : B.Space) :
    (A.Frame (B.chart x)).snapshot ((A.Frame (B.chart x)).snapBack (B.view x)) = B.view x :=
  x.property

end Reel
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


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

abbrev pair (y : Y) := (A.Frame (B.state y)).Pair

def read (x : B.Space) : B.pair (B.key x) := (A.Frame (B.chart x)).snapBack (B.view x)

theorem put_read (x : B.Space) : B.atKey (B.key x) (B.read x) = x :=
  Subtype.ext (Prod.ext rfl (B.snap x))

theorem read_put (y : Y) (p : B.pair y) : B.read (B.atKey y p) = p :=
  (A.Frame (B.state y)).decode_snap p

theorem prev (y : Y) : U.Link (B.state (B.step.symm y)).val (B.state y).val := by
  simpa only [MeasurableEquiv.apply_symm_apply] using B.link (B.step.symm y)

def roll (y : Y) : B.pair y ≃ᵐ B.pair (B.step.symm y) :=
  (A.returns (B.prev y)).pairs _ _

def back (x : B.Space) := B.atKey (B.step.symm (B.key x)) (B.roll _ (B.read x))

theorem back_put (y : Y) (p : B.pair y) :
    B.back (B.atKey y p) = B.atKey (B.step.symm y) (B.roll y p) :=
  congrArg (fun a ↦ B.atKey (B.step.symm y) (B.roll y a)) (B.read_put y p)

end Reel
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


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

theorem all_atKey {P : B.Space → Prop} (h : ∀ y, ∀ p : B.pair y, P (B.atKey y p)) :
    ∀ x, P x := fun x ↦ Eq.mp (congrArg P (B.put_read x)) (h _ _)

theorem at_inj (y : Y) : Function.Injective (B.atKey y) := by
  intro p q h
  exact (A.Frame (B.state y)).snapshot_emb.injective (congrArg B.view h)

theorem key_at (y : Y) (p : B.pair y) : B.key (B.atKey y p) = y := rfl

theorem bij : Function.Bijective B.back := by
  constructor
  · intro a b
    induction a using B.all_atKey with | _ y p =>
    induction b using B.all_atKey with | _ z q =>
    intro h
    rw [B.back_put,B.back_put] at h
    have he := congrArg B.key h
    rw [B.key_at,B.key_at] at he
    obtain rfl := B.step.symm.injective he
    exact congrArg _ ((B.roll y).injective (B.at_inj _ h))
  refine B.all_atKey (P := fun a ↦ ∃ b, B.back b = a) ?_
  intro y
  obtain ⟨z,rfl⟩ := B.step.symm.surjective y
  intro p
  obtain ⟨q,rfl⟩ := (B.roll z).surjective p
  exact ⟨B.atKey z q,B.back_put z q⟩

end Reel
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


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

def pulse (t : ℝ) (x : B.Space) := B.atKey (B.key x)
  ((A.Frame (B.chart x)).V.together.move t (B.read x))

theorem mpulse (t : ℝ) : Measurable (B.pulse t) :=
  (B.mkey.prodMk ((A.canopy B.mchart).watch_up B.mview
    (measurable_const (a := t)))).subtype_mk

theorem mback : Measurable B.back := by
  have hs := B.step.symm.measurable.comp B.mkey
  have hg := B.meas.comp hs
  have hr : Measurable fun x ↦ (B.state (B.step.symm (B.key x))).val.2.1 :=
    (measurable_subtype_coe.comp hg).snd.fst
  have hp := (A.canopy B.mchart).watch B.mview
  exact (hs.prodMk (((A.canopy hg).wrap (hr.mul hp.fst.fst) (hr.inv.mul hp.fst.snd)).prodMk
    ((A.canopy hg).wrap (hr.mul hp.snd.fst) (hr.inv.mul hp.snd.snd)))).subtype_mk

end Reel
end PMix.Lineage.Atlas
end
