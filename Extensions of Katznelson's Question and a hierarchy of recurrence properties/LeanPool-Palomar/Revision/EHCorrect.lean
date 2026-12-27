module
public import Revision.EHPredict

/-! Arbitrarily cheap auxiliary information makes a finite prediction exact. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


open Lifting MeasurableSpace
variable {Z : Process} {A B C : Set Z.Y}

open scoped Classical
variable {P : Type} [Fintype P] [Nonempty P] [MeasurableSpace P] [MeasurableSingletonClass P]
    {f : Z.Y → P}

scoped instance option_space (V : Type) : MeasurableSpace (Option V) := ⊤
scoped instance option_singleton (V : Type) : MeasurableSingletonClass (Option V) :=
  ⟨fun _ => trivial⟩

theorem correction (ha : MeasurableSet A) {r : ℤ} (hf : Measurable[future Z A r,_] f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (k : ℕ) (e : Z.Y → Option P), Measurable e ∧ observableEntropy Z.μ e < ε ∧
      Determines (fun x => (name Z (bit A) k (Z.R r x),e x)) f := by
  have ht := (continuous_entropyErrorBound (Fintype.card P)).continuousAt (x:=0)
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp
    (ht (gt_mem_nhds (show entropyErrorBound (Fintype.card P) 0 < ε by simpa using he)))
  obtain ⟨k,p,hp⟩ := predict ha hf hd
  let g := p ∘ name Z (bit A) k ∘ Z.R r
  have hg : Measurable g :=
    (measurable_of_finite p).comp ((name_meas (Z:=Z) (bit_meas ha) k).comp (Z.mp _).measurable)
  have hm : Measurable f := hf.mono (future_le Z A ha _) le_rfl
  let e := fun x => if f x = g x then none else some (f x)
  have hme : Measurable e := measurable_const.ite (measurableSet_eq_fun hm hg)
    ((measurable_of_finite (@some P)).comp hm)
  refine ⟨k,e,hme,(observableEntropy_correction_le Z.μ hm hg).trans_lt ?_,?_⟩
  · apply hδ
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
    exact hp
  intro x y h
  have hg' : g x = g y := congrArg p (congrArg Prod.fst h)
  have he' : e x = e y := congrArg Prod.snd h
  unfold e at he'
  grind

end Katznelson.TailBound
end
