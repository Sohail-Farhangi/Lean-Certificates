module

public import PCoeff.LineageReel
public import PMix.ReelLevel
public import PMix.ReelLaw
public import PMix.ReelKey
public import PMix.ReelPulse
public import PMix.ReelClock
public import PMix.ReelWhen

/-! # Shift laws and covariant time pulses -/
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


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

def retreat [StandardBorelSpace Y] : B.Space ≃ᵐ B.Space :=
  let E := Equiv.ofBijective _ B.bij
  ⟨E,B.mback,inverse_meas E B.mback⟩

def advance : Equiv.Perm B.Space := (Equiv.ofBijective _ B.bij).symm

theorem ab (x : B.Space) : B.advance (B.back x) = x := B.advance.apply_symm_apply x

theorem ba (x : B.Space) : B.back (B.advance x) = x := B.advance.symm_apply_apply x

def level (a : ℤ) : B.Space → B.Space := ⇑(B.advance ^ a)

theorem lzero : B.level 0 = id := by rw [level,_root_.zpow_zero]; rfl

theorem lone : B.level 1 = B.advance := by rw [level,_root_.zpow_one]

theorem ladd (a b : ℤ) : B.level (a+b) = B.level a ∘ B.level b := by
  rw [level,_root_.zpow_add]; rfl

theorem lsucc (a : ℤ) : B.level (a+1) = B.advance ∘ B.level a := by
  rw [add_comm,B.ladd,B.lone]

theorem lpred (a : ℤ) : B.level (a-1) = B.back ∘ B.level a := by
  have he : B.level (-1) = B.back := by rw [level,_root_.zpow_neg,_root_.zpow_one]; rfl
  rw [sub_eq_add_neg,add_comm,B.ladd,he]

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

variable {ν : Measure B.Space}

structure Law (ν : Measure B.Space) : Prop where
  levels : MeasurePreserving B.back ν ν
  vert : ∀ q : ℚ, MeasurePreserving (B.pulse q) ν ν

def switch (i : ℤ × ℚ) : B.Space → B.Space :=
  B.level (-i.1) ∘ B.pulse i.2 ∘ B.level i.1

variable [StandardBorelSpace Y]

theorem level_law (h : B.Law ν) (a : ℤ) : MeasurePreserving (B.level a) ν ν := by
  induction a using RoofMap.intSteps with
  | zero => rw [B.lzero]; exact MeasurePreserving.id _
  | succ a ih =>
    rw [B.lsucc]
    exact (show MeasurePreserving B.retreat ν ν from h.levels).symm.comp ih
  | pred a ih =>
    rw [B.lpred]
    exact h.levels.comp ih

theorem switch_law (h : B.Law ν) (i : ℤ × ℚ) : MeasurePreserving (B.switch i) ν ν :=
  (B.level_law h _).comp ((h.vert _).comp (B.level_law h _))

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

theorem key_back (x : B.Space) : B.key (B.back x) = B.step.symm (B.key x) := rfl
theorem key_forward (x : B.Space) : B.key (B.advance x) = B.step (B.key x) := by
  apply B.step.symm.injective
  rw [← B.key_back,B.ba,MeasurableEquiv.symm_apply_apply]

theorem key_pulse (t : ℝ) (x : B.Space) : B.key (B.pulse t x) = B.key x := rfl

theorem shifted_key {x z : B.Space} (h : B.key x = B.key z) (a : ℤ) :
    B.key (B.level a x) = B.key (B.level a z) := by
  induction a using RoofMap.intSteps with
  | zero => rw [B.lzero]; exact h
  | succ a ih => rw [B.lsucc,Function.comp_apply,Function.comp_apply,B.key_forward,B.key_forward,ih]
  | pred a ih => rw [B.lpred,Function.comp_apply,Function.comp_apply,B.key_back,B.key_back,ih]

theorem inverse_level (a : ℤ) (x : B.Space) : B.level (-a) (B.level a x) = x := by
  change (B.level (-a) ∘ B.level a) x = x
  rw [← B.ladd,neg_add_cancel,B.lzero]
  rfl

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

theorem read_pulse (x : B.Space) (t : ℝ) :
    B.read (B.pulse t x) = (A.Frame (B.chart x)).V.together.move t (B.read x) :=
  B.read_put _ _

theorem read_back (x : B.Space) :
    B.read (B.back x) = B.roll (B.key x) (B.read x) := B.read_put _ _

theorem back_pulse (x : B.Space) (t : ℝ) :
    B.back (B.pulse t x) =
    B.pulse ((B.chart (B.back x)).val.2.1⁻¹*t) (B.back x) := by
  let v := B.state (B.step.symm (B.key x))
  let F := A.returns (B.prev (B.key x))
  change B.atKey (B.step.symm (B.key x)) (B.roll (B.key x) (B.read (B.pulse t x))) =
    B.atKey (B.step.symm (B.key x))
      ((A.Frame v).V.together.move (v.val.2.1⁻¹*t) (B.read (B.back x)))
  rw [B.read_pulse,B.read_back]
  refine congrArg (B.atKey _) (Prod.ext ?_ ?_)
  · exact F.vertical t (B.read x).1
  exact F.vertical t (B.read x).2

theorem forward_pulse (x : B.Space) (t : ℝ) :
    B.advance (B.pulse t x) = B.pulse ((B.chart x).val.2.1*t) (B.advance x) := by
  apply B.bij.injective
  rw [B.ba,B.back_pulse,B.ba,inv_mul_cancel_left₀ (A.ratio (B.chart x)).1.ne']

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

theorem pulse_lift (x : B.Space) (t : ℝ) (a : ℤ) :
    ∃ s : ℝ, ∀ z : B.Space, B.key z = B.key x →
      B.level a (B.pulse t z) = B.pulse s (B.level a z) := by
  induction a using RoofMap.intSteps with
  | zero => exact ⟨t,fun z _ ↦ by rw [B.lzero]; rfl⟩
  | succ a ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨(B.chart (B.level a x)).val.2.1*s,fun z h ↦ ?_⟩
    have he := congrArg B.state (B.shifted_key h a)
    rw [B.lsucc,Function.comp_apply,Function.comp_apply,hs z h,B.forward_pulse]
    change B.chart (B.level a z) = B.chart (B.level a x) at he
    rw [he]
  | pred a ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨(B.chart (B.back (B.level a x))).val.2.1⁻¹*s,fun z h ↦ ?_⟩
    have he := congrArg (B.state ∘ B.step.symm) (B.shifted_key h a)
    rw [B.lpred,Function.comp_apply,Function.comp_apply,hs z h,B.back_pulse]
    change B.chart (B.back (B.level a z)) = B.chart (B.back (B.level a x)) at he
    rw [he]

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

theorem pulse_time (i : ℤ × ℚ) (y : Y) :
    ∃ s : ℝ, (i.1 = 0 → s = i.2) ∧
      ∀ x : B.Space, B.key x = y → B.switch i x = B.pulse s x := by
  by_cases hi : i.1 = 0
  · refine ⟨i.2,fun _ ↦ rfl,fun x _ ↦ ?_⟩
    simp only [switch,hi,neg_zero,B.lzero,Function.comp_id,Function.id_comp]
  let z := B.atKey y ((A.Frame (B.state y)).snapBack 0)
  obtain ⟨s,hs⟩ := B.pulse_lift (B.level i.1 z) i.2 (-i.1)
  refine ⟨s,fun h ↦ (hi h).elim,fun x hx ↦ ?_⟩
  have h := hs (B.level i.1 x) (B.shifted_key (show B.key x = B.key z from hx) _)
  rw [B.inverse_level] at h
  exact h

def whenAt (i : ℤ × ℚ) (x : B.Space) := (B.pulse_time i (B.key x)).choose

theorem pulse_real (i : ℤ × ℚ) (x : B.Space) :
    B.switch i x = B.pulse (B.whenAt i x) x :=
  (B.pulse_time i (B.key x)).choose_spec.2 _ rfl

end Reel
end PMix.Lineage.Atlas
end
