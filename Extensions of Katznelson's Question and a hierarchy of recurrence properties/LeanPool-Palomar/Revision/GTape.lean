module
public import Revision.GFlat
public import Revision.GRound

/-! All centered times are germs of sums of entries. No independence assumption on the entries is required. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


inductive Tape : Time → Prop where
  | zero : Tape (fun _ => 0)
  | entry (A : Register) (i j : A.I) (h : i ≠ j) : Tape (fun t => A.M t i j)
  | add {f g} : Tape f → Tape g → Tape (fun n => f n + g n)
  | agree {f g} : Tape f → f =ᶠ[around] g → Tape g

theorem Flat.rounded {f : Phase} (hf : Flat f) : Tape (fun n => rnd (f n)) := by
  induction hf with
  | zero =>
    have hz : rnd 0 = 0 := by simpa using rnd_int 0
    simpa only [hz] using Tape.zero
  | term A i j h a =>
    refine (Tape.entry (A.enlarged a j) (some i) none (show some i ≠ none by simp)).agree (Eventually.of_forall fun t => ?_)
    change A.rc a j t i = _
    rw [Register.rc,A.col_off h]
  | add hf hg hi hj => exact (hi.add hj).agree (EventuallyEq.symm (small_sum hf.centered hg.centered))

theorem Tape.flat {f : Time} (hf : Tape f) :
    ∃ p : Phase, Flat p ∧ (fun n => (f n:ℝ)) =ᶠ[around] p := by
  induction hf with
  | zero => exact ⟨_,.zero,Eventually.of_forall fun _ => Int.cast_zero⟩
  | entry A i j h =>
    exact ⟨_,.term A i j h 1,Eventually.of_forall fun _ => (one_mul _).symm⟩
  | add _ _ hi hj =>
    obtain ⟨p,hp,hi⟩ := hi
    obtain ⟨q,hq,hj⟩ := hj
    exact ⟨_,hp.add hq,by simp only [Int.cast_add]; exact hi.add hj⟩
  | agree _ eq hi =>
    obtain ⟨p,hp,hi⟩ := hi
    exact ⟨p,hp,(eq.symm.fun_comp ((↑) : ℤ → ℝ)).trans hi⟩

theorem express {f : Phase} (h : Centered f) : ∃ p : Phase, Flat p ∧ f =ᶠ[around] p := by
  induction h with
  | zero => exact ⟨_,.zero,.rfl⟩
  | var => exact (Tape.entry basic (1:Fin 2) (0:Fin 2) (show (1:Fin 2) ≠ 0 by decide)).flat
  | add _ _ hi hj =>
    obtain ⟨p,hp,hi⟩ := hi
    obtain ⟨q,hq,hj⟩ := hj
    exact ⟨_,hp.add hq,hi.add hj⟩
  | mul _ _ hi hj =>
    obtain ⟨p,hp,hi⟩ := hi
    obtain ⟨q,hq,hj⟩ := hj
    exact ⟨_,hp.mul hq,hi.mul hj⟩
  | scale a _ hi =>
    obtain ⟨p,hp,hi⟩ := hi
    exact ⟨_,hp.scale a,hi.fun_comp (fun x => a*x)⟩
  | round _ hi =>
    obtain ⟨p,hp,hi⟩ := hi
    exact (hp.rounded.agree (hi.symm.fun_comp rnd)).flat

theorem integral {p : Time} (h : IntegralCentered p) : Tape p := by
  obtain ⟨f,hf,hg⟩ := express h
  exact hf.rounded.agree ((hg.symm.fun_comp rnd).trans
    (Eventually.of_forall fun _ => rnd_int _))

end Katznelson.Expressions
end
