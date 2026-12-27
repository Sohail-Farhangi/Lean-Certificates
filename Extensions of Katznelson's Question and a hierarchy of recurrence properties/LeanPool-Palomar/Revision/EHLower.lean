module
public import Revision.EHCorrect
public import Revision.EHLoss

/-! A finite observable of the infinite future cannot absorb the information created by the initial block. -/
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

theorem cond_lower (ha : MeasurableSet A) {n : ℕ}
    (hf : Measurable[future Z A n,_] f) :
    (n:ℝ)*rate Z (bit A) ≤ cost Z.μ (name Z (bit A) n) f := by
  have hb := bit_meas ha
  have hm : Measurable f := hf.mono (future_le Z A ha _) le_rfl
  by_contra! hx
  obtain ⟨k,e,he,hs,hd⟩ := correction ha hf (sub_pos.mpr hx)
  have hp := (name_meas (Z:=Z) hb k).comp (Z.mp n).measurable
  have ht := name_meas (Z:=Z) hb n
  have h₁ := rate_lower (Z:=Z) hb n k
  rw [gap_eq hb] at h₁
  have h₂ := cost_loss Z.μ hp ht he
  have h₃ := cost_anti Z.μ hm ht (hp.prodMk he) hd
  linarith

omit [Fintype P] [Nonempty P] [MeasurableSingletonClass P] in
theorem tail_meas {n : ℕ} (hf : Measurable[remote Z A,_] f) (i : ℤ) :
    Measurable[future Z A i,_] (name Z f n) := by
  let : MeasurableSpace Z.Y := future Z A i
  refine Measurable.of_eval fun j => ?_
  intro U hu
  exact remote_le Z A i _ (remote_shift (hf hu) j.val)

end Katznelson.TailBound
end
