module
public import Revision.EHCorrect
public import Revision.EHUpper

/-! One fixed finite-window decoder, used at every symbol of an arbitrary-length name. -/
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

theorem joint_le (ha : MeasurableSet A) (hf : Measurable[remote Z A,_] f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ n : ℕ, observableEntropy Z.μ (fun x => (name Z f n x,name Z (bit A) n x)) ≤
      info Z (bit A) m + n*(rate Z (bit A)+ε) + n*ε := by
  have hb := bit_meas ha
  obtain ⟨k,e,he',hs,hd⟩ := correction ha (hf.mono (remote_le Z A 0) le_rfl) he
  obtain ⟨m,hk,h₁⟩ := upper_context (Z:=Z) hb he k
  refine ⟨m,fun n => ?_⟩
  have hm' := name_meas (Z:=Z) hb (n+m)
  have he'' := name_meas (Z:=Z) he' n
  have hx : info Z e n ≤ n*ε := by
    have hv := observableEntropy_fin_le Z.μ (fun i : Fin n => e ∘ Z.R i.val)
      (fun i => he'.comp (Z.mp _).measurable)
    simp only [stationary he',sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg _))
  apply le_trans _ (add_le_add (h₁ n) hx)
  apply le_trans _ (observableEntropy_prod_le Z.μ hm' he'')
  apply entropy_le Z.μ (hm'.prodMk he'')
  intro x y h
  simp only [Prod.mk.injEq] at h ⊢
  refine ⟨funext fun i => hd (Z.R i.val x) (Z.R i.val y) (Prod.ext ?_ (congrFun h.2 i)),
    (cut_iff n m).mp h.1 |>.2⟩
  simp only [Z.zero]
  refine name_iff.mpr fun j hj => ?_
  rw [← Z.add,← Z.add]
  simpa only [Nat.cast_add] using name_iff.mp h.1 (j+i.val) (by omega)

end Katznelson.TailBound
end
