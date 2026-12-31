module

public import PMix.TapeIndex

/-! # Invariant intrinsic pair law and transport in every realized history -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]

namespace Index
variable (I : U.Index ω Y)

theorem vertical (y : Y) (t : ℝ) :
    MeasurePreserving ((A.Frame (I.node y)).V.together.move t)
      ((I.reel A).inside I.kernel y) ((I.reel A).inside I.kernel y) := by
  obtain ⟨b,k,hb,_,ht,_⟩ := realize_adjacent (I.real y)
  have hJ : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 (I.pairLaw y)) :=
    A.picture_limit (b := b) (k := k) ht.snd_nhds
  exact A.intrinsic_preserves (u := I.node y) hb ht.fst_nhds hJ t

theorem roll (y : Y) :
    MeasurePreserving ((I.reel A).roll y) ((I.reel A).inside I.kernel y)
      ((I.reel A).inside I.kernel (I.shift.symm y)) := by
  let z := I.shift.symm y
  obtain ⟨b,k,_,_,ht,hs⟩ := realize_adjacent (I.real z)
  have he : I.play z 1 = I.play y 0 := by
    unfold z
    rw [← I.next_zero,MeasurableEquiv.apply_symm_apply]
  rw [he] at hs
  have hJ : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 (I.pairLaw z)) :=
    A.picture_limit (b := b) (k := k) ht.snd_nhds
  have hL : Tendsto (fun j ↦ seen U ω (b j+1) (k j)) atTop (𝓝 (I.pairLaw y)) :=
    A.picture_limit (b := fun j ↦ b j+1) (k := k) hs.snd_nhds
  exact A.intrinsic_step (u := I.node z) (v := I.node y) ((I.reel A).prev y)
    ht.fst_nhds hs.fst_nhds hJ hL

theorem family {m : Measure Y} (h : MeasurePreserving I.shift m m) :
    (I.reel A).Family m I.kernel :=
  ⟨h,.of_forall (I.roll A),fun q ↦ .of_forall fun y ↦ I.vertical A y q⟩

end Index
end PMix.Reversal.Atlas
