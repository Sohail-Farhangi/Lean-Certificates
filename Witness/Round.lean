module
public import Witness.Ultra
/-! An integer-valued difference smaller than one in absolute value vanishes. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter Finset

def Whole (x : Far ℝ) : Prop := Germ.LiftPred (fun a : ℝ => ∃ m : ℤ, a = m) x
def Small (ε : ℝ) (x : Far ℝ) : Prop := Germ.LiftPred (fun a : ℝ => |a| < ε) x

theorem Whole.sub {x y : Far ℝ} (hx : Whole x) (hy : Whole y) : Whole (x - y) := by
  induction x,y using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_sub]
    refine Germ.liftPred_coe.mpr ?_
    filter_upwards [Germ.liftPred_coe.mp hx,Germ.liftPred_coe.mp hy] with i hi hj
    obtain ⟨m,hm⟩ := hi
    obtain ⟨n,hn⟩ := hj
    exact ⟨m - n, by rw [Pi.sub_apply,hm,hn,Int.cast_sub]⟩

theorem Small.sub {x y : Far ℝ} {ε : ℝ} (hx : Small ε x) (hy : Small ε y) :
    Small (2 * ε) (x-y) := by
  induction x,y using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_sub]
    refine Germ.liftPred_coe.mpr ?_
    filter_upwards [Germ.liftPred_coe.mp hx,Germ.liftPred_coe.mp hy] with i hi hj
    rw [two_mul]
    exact (abs_sub _ _).trans_lt (add_lt_add hi hj)

theorem Whole.vanish {x : Far ℝ} {ε : ℝ} (hx : Whole x) (hs : Small ε x) (h : ε ≤ 1) :
    x = 0 := by
  induction x using Germ.inductionOn with
  | h f =>
    rw [← Germ.coe_zero,Germ.coe_eq]
    filter_upwards [Germ.liftPred_coe.mp hx,Germ.liftPred_coe.mp hs] with i hi hj
    obtain ⟨m,hm⟩ := hi
    have hh : |f i| < 1 := lt_of_lt_of_le hj h
    rw [hm,abs_lt] at hh
    have mk : -1 < m ∧ m < 1 := by exact_mod_cast hh
    rw [hm,show m = 0 by omega,Int.cast_zero]
    rfl

theorem Deg.transfer {p q : MapB (Far ℝ)} {s : Block} {d : ℕ} {ε : ℝ}
    (hp : Deg s d p) (hq : ∀ E, Disjoint E s → Whole (q E))
    (herr : ∀ E, Disjoint E s → Small ε (p E - q E))
    (h : 2^(d+1) * ε ≤ 1) : Deg s d q := by
  induction d generalizing p q ε s with
  | zero =>
    intro E hd
    have he := (herr E hd).sub (herr ∅ (by simp))
    rw [hp E hd,show p ∅ - q E - (p ∅ - q ∅) = q ∅ - q E by abel] at he
    exact (sub_eq_zero.mp (((hq ∅ (by simp)).sub (hq E hd)).vanish he (by simpa using h))).symm
  | succ d ih =>
    intro D hd
    refine ih (ε := 2*ε) (hp D hd) ?_ ?_ ?_
    · intro E hE
      have he := (disjoint_union_right.mp hE).1
      exact (hq _ (disjoint_union_left.mpr ⟨hd,he⟩)).sub (hq E he)
    · intro E hE
      have he := (disjoint_union_right.mp hE).1
      have a := (herr _ (disjoint_union_left.mpr ⟨hd,he⟩)).sub (herr E he)
      convert a using 1
      simp only [jump]
      abel
    · rw [pow_succ _ (d+1),mul_assoc] at h
      exact h

def farRound : Far ℝ → Far ℝ := Germ.map (fun a : ℝ => (rnd a : ℝ))

theorem farRound_zero : farRound 0 = 0 := by
  have h : rnd 0 = 0 := by simpa using rnd_int 0
  change (Germ.ofFun (fun _ : ℕ => (rnd 0 : ℝ)) : Far ℝ) =
    Germ.ofFun (fun _ : ℕ => (0 : ℝ))
  simp [h]

theorem farRound_whole (x : Far ℝ) : Whole (farRound x) := by
  refine Germ.inductionOn x ?_
  intro f
  exact Germ.liftPred_coe.mpr (Eventually.of_forall fun i => ⟨rnd (f i), rfl⟩)

theorem CloseZ.small {x : Far ℝ} {ε : ℝ} (hx : CloseZ ε x) :
    Small ε (x - farRound x) := by
  induction x using Germ.inductionOn with
  | h f => exact hx

theorem Deg.round {p : MapB (Far ℝ)} {d : ℕ}
    (hp : Deg ∅ d p) (h : ∀ E, CloseZ (1/2^(d+1)) (p E)) :
    Deg ∅ d (fun E => farRound (p E)) := by
  refine hp.transfer (ε := 1/2^(d+1)) (fun E _ => farRound_whole _)
    (fun E _ => (h E).small) ?_
  rw [mul_one_div,div_self (by positivity)]

end Witness
