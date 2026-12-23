module
public import Witness.Near
public import Witness.DegreeAlgebra
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
/-! One free ultrafilter serves all stages. The entries in a germ
may depend on the stage; a finite color is constant on a large set. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter

abbrev horizon : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))
abbrev Far (A : Type) := Germ horizon A
theorem horizon_le : horizon ≤ atTop := Ultrafilter.of_le (atTop : Filter ℕ)

theorem lift_palette {A C : Type} [Finite C] (c : A → C) :
    ∃ d : Far A → C, ∀ f : ℕ → A, ∀ᶠ j in horizon, c (f j) = d f := by
  have aux (x : Far A) : ∃ k, Germ.LiftPred (fun a => c a = k) x := by
    refine Germ.inductionOn x ?_
    intro f
    have h : ∃ᶠ j in horizon, ∃ k, c (f j) = k :=
      (Eventually.of_forall fun j => ⟨_, rfl⟩).frequently
    obtain ⟨k,hk⟩ := frequently_exists.mp h
    exact ⟨k, Germ.liftPred_coe.mpr ((Ultrafilter.frequently_iff_eventually (f := Ultrafilter.of (atTop : Filter ℕ))).mp hk)⟩
  choose d hd using aux
  exact ⟨d,fun f => Germ.liftPred_coe.mp (hd f)⟩

theorem round_nearest {x : ℝ} (m : ℤ) : |x - rnd x| ≤ |x - m| := by
  obtain ⟨hl,hu⟩ := rnd_bound x
  rcases lt_trichotomy m (rnd x) with h | h | h
  · have h' : (m : ℝ)+1 ≤ rnd x := by exact_mod_cast h
    exact (abs_le.mpr ⟨by linarith,hu⟩).trans (le_trans (by linarith) (le_abs_self _))
  · rw [h]
  · have h' : (rnd x : ℝ)+1 ≤ m := by exact_mod_cast h
    exact (abs_le.mpr ⟨by linarith,hu⟩).trans (le_trans (by linarith) (neg_le_abs _))

def CloseZ (ε : ℝ) (x : Far ℝ) : Prop :=
  Germ.LiftPred (fun a : ℝ => |a - rnd a| < ε) x

theorem CloseZ.zero {ε : ℝ} (he : 0 < ε) : CloseZ ε 0 := by
  change CloseZ ε (Germ.ofFun (fun _ : ℕ => (0 : ℝ)))
  have h : rnd 0 = 0 := by simpa using rnd_int 0
  exact Germ.liftPred_coe.mpr (Eventually.of_forall (by simp [h,he]))

theorem CloseZ.mono {a b : ℝ} {x : Far ℝ} (h : CloseZ a x) (hle : a ≤ b) :
    CloseZ b x := by
  induction x using Germ.inductionOn with
  | h f =>
    exact Germ.liftPred_coe.mpr ((Germ.liftPred_coe.mp h).mono (fun _ hx => lt_of_lt_of_le hx hle))

theorem CloseZ.add {a b : ℝ} {x y : Far ℝ} (h : CloseZ a x) (k : CloseZ b y) :
    CloseZ (a+b) (x+y) := by
  induction x, y using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_add]
    refine Germ.liftPred_coe.mpr ?_
    filter_upwards [Germ.liftPred_coe.mp h,Germ.liftPred_coe.mp k] with i hi hj
    change |f i - rnd (f i)| < a at hi
    change |g i - rnd (g i)| < b at hj
    refine (round_nearest (rnd (f i) + rnd (g i))).trans_lt ?_
    simp only [Pi.add_apply,Int.cast_add]
    rw [show f i + g i - (↑(rnd (f i)) + ↑(rnd (g i))) =
          (f i - rnd (f i)) + (g i - rnd (g i)) by ring]
    exact (abs_add_le _ _).trans_lt (add_lt_add hi hj)

end Witness
