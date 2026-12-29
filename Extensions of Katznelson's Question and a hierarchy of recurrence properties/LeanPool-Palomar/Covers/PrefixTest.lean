module
public import Covers.Daily

/-! Prefix agreement suffices for any continuous real-valued test on the two sequences. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Refreshing
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Stages Spin Finset

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]

def agree (n : ℕ) (x y : (ℕ → X) × (ℕ → Y)) :=
  ∀ j < n, x.1 j = y.1 j ∧ x.2 j = y.2 j

theorem prefix_bound (f : C((ℕ → X) × (ℕ → Y),ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ n, ∀ x y, agree n x y → |f x - f y| ≤ ε := by
  let A := (ℕ → X) × (ℕ → Y)
  let K (n : ℕ) := {z : A × A | ε ≤ |f z.1 - f z.2| ∧ agree n z.1 z.2}
  have hc (n : ℕ) : IsClosed (K n) := by
    change IsClosed ({z : A × A | ε ≤ |f z.1 - f z.2|} ∩ {z | agree n z.1 z.2})
    refine IsClosed.inter (isClosed_le continuous_const
      ((f.continuous.comp continuous_fst).sub (f.continuous.comp continuous_snd)).abs) ?_
    have heq : {z : A × A | agree n z.1 z.2} =
        ⋂ j < n, {z : A × A | z.1.1 j = z.2.1 j ∧ z.1.2 j = z.2.2 j} := by
      ext; simp [agree]
    rw [heq]
    refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    change IsClosed ({z : A × A | z.1.1 j = z.2.1 j} ∩ {z | z.1.2 j = z.2.2 j})
    exact
      (isClosed_eq ((continuous_apply _).comp continuous_fst.fst)
        ((continuous_apply _).comp continuous_snd.fst)).inter
      (isClosed_eq ((continuous_apply _).comp continuous_fst.snd)
        ((continuous_apply _).comp continuous_snd.snd))
  have ha : Antitone K := fun _ _ h _ hz => ⟨hz.1,fun i hi => hz.2 i (hi.trans_le h)⟩
  by_contra! hh
  obtain ⟨⟨x,y⟩,h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    (fun i j => ⟨max i j,ha (le_max_left _ _),ha (le_max_right _ _)⟩)
    (fun n => by obtain ⟨x,y,heq,hxy⟩ := hh n; exact ⟨(x,y),hxy.le,heq⟩)
    (fun n => (hc n).isCompact) hc
  have heq (i : ℕ) := (mem_iInter.mp h (i+1)).2 i (Nat.lt_succ_self i)
  have hxy : x = y := Prod.ext (funext fun i => (heq i).1) (funext fun i => (heq i).2)
  have h' : ε ≤ |f x - f y| := (mem_iInter.mp h 0).1
  rw [hxy,sub_self,abs_zero] at h'
  exact not_le_of_gt he h'

end Katznelson.Eleven.Refreshing
end
