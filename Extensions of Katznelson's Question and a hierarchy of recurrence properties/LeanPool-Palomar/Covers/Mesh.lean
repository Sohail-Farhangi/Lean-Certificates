module
public import Covers.Daily

/-! A compact family of observables has a common finite mesh in its spin coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Refreshing
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Stages Spin Finset

variable {P : Type} [TopologicalSpace P] [CompactSpace P]

theorem finite_min {J : Type} {w : J → ℝ} (hw : ∀ i, 0 < w i) (A : Finset J) :
    ∃ δ > 0, ∀ i ∈ A, δ ≤ w i := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i A _ ih =>
    obtain ⟨δ,hd,h⟩ := ih
    refine ⟨min δ (w i),lt_min hd (hw i),fun j hj => ?_⟩
    rcases mem_insert.mp hj with h'|h'
    · exact h'.symm ▸ min_le_right _ _
    exact (min_le_left _ _).trans (h j h')

theorem mesh {f : P → Locks → ℝ} (hf : Continuous (uncurry f)) {ε : ℝ} (he : 0 < ε) :
    ∃ I : Finset Slot, ∃ δ > 0, ∀ p k l, (∀ i ∈ I, dist (k i) (l i) < δ) →
      |f p k - f p l| ≤ ε := by
  classical
  let J := Slot × Set.Ioi (0:ℝ)
  let E := {x : P × Locks × Locks | ε ≤ |f x.1 x.2.1 - f x.1 x.2.2|}
  have hc : IsCompact E := (isClosed_le continuous_const
    (((hf.comp (continuous_fst.prodMk continuous_snd.fst)).sub
      (hf.comp (continuous_fst.prodMk continuous_snd.snd))).abs)).isCompact
  let C (i : J) := {x : P × Locks × Locks | dist (x.2.1 i.1) (x.2.2 i.1) ≤ i.2.val}
  have hs (i : J) : IsClosed (C i) := isClosed_le
    (((continuous_apply i.1).comp continuous_snd.fst).dist
      ((continuous_apply i.1).comp continuous_snd.snd)) continuous_const
  by_contra! hn
  obtain ⟨⟨p,k,l⟩,he',hh⟩ := hc.inter_iInter_nonempty C hs (by
    intro A
    obtain ⟨δ,hδ,hm⟩ := finite_min (w:=fun i : J => i.2.val) (fun i => i.2.property) A
    obtain ⟨p,k,l,hk,hl⟩ := hn (A.image Prod.fst) δ hδ
    exact ⟨(p,k,l),hl.le,mem_iInter₂.mpr fun i hi =>
      (hk i.1 (mem_image_of_mem _ hi)).le.trans (hm i hi)⟩)
  have hkl : k = l := by
    funext i
    by_contra hne
    have hh' := dist_pos.mpr hne
    have hu : dist (k i) (l i) ≤ dist (k i) (l i)/2 :=
      mem_iInter.mp hh (i,⟨_,half_pos hh'⟩)
    linarith
  change ε ≤ |f p k - f p l| at he'
  rw [hkl,sub_self,abs_zero] at he'
  exact (not_le_of_gt he) he'

end Katznelson.Eleven.Refreshing
end
