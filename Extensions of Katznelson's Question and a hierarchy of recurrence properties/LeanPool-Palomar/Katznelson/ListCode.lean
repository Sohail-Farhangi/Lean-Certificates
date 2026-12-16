module
public import Katznelson.ListStamps

/-! The second total involves the profile selected by the first trigger. At and above the pivot this is already a constant of the roof. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

theorem v_high {i : ℕ} (hi : t ≤ i) :
    value (R.part P b d A) (R.face P h b d) i =
      value (R.K P A) (R.H P h) i := by
  rw [value,value,R.response_high P h b d hi]
  rfl

theorem step_above {i : ℕ} (hi : t < i) :
    step (R.part P b d A) (R.face P h b d) i =
      step (R.K P A) (R.H P h) i := by
  have hz : (R.part P b d A).z i = (R.K P A).z i := by
    simp only [part,K,cut,R.noise_high (A:=A) b d hi]
  have hw : (R.face P h b d).w i = (R.H P h).w i := (R.high b d hi.le).1
  rw [step,step,hz,hw,R.v_high P h b d hi.le]

variable (s : Shift A t) (x : Hand t) (e : Extra)

theorem code_eq :
    tag (R.part P b (R.index P h s x e) A) (R.face P h b (R.index P h s x e)) =
    (∑ i ∈ range t, step (R.part P b (R.index P h s x e) A)
      (R.face P h b (R.index P h s x e)) i) + s.2.1 := by
  let j := R.index P h s x e
  let f := step (R.part P b j A) (R.face P h b j)
  have hu : ∑ i ∈ Ico (t+1) R.n, f i =
      ∑ i ∈ Ico (t+1) R.n, step (R.K P A) (R.H P h) i :=
    sum_congr rfl fun _ hi => R.step_above P h b j (mem_Ico.mp hi).1
  have hw : (R.face P h b j).w t = R.z.w t := (R.high b j le_rfl).1
  change ∑ i ∈ range R.n, f i = (∑ i ∈ range t, f i) + _
  rw [pieces f R.above,hu]
  have hf : f t = (s.2.1 - R.zOffset P h) +
      (R.z.w t : ZMod 5) • value (R.K P A) (R.H P h) t := by
    unfold f step
    rw [R.z_at P h b s x e,hw,R.v_high P h b j le_rfl]
  rw [hf,zOffset]
  abel

end Roof

end Katznelson.Refresh
end
