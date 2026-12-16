module
public import Katznelson.GateTurn

/-! The eight possible signed largest-coordinate labels, with an arbitrary fixed tie rule. -/
@[expose] public section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

abbrev Axis := Bool × Bool
abbrev Label := Axis × Bool

def coord (q : ℍ) (i : Axis) : ℝ :=
  if i.1 then (if i.2 then q.imK else q.imJ) else (if i.2 then q.imI else q.re)

def signed (q : ℍ) (i : Label) := if i.2 then coord q i.1 else -coord q i.1

theorem energy (q : ℍ) : ∑ i : Axis, coord q i ^ 2 = ‖q‖ ^ 2 := by
  rw [sq ‖q‖,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def',
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,coord,↓reduceIte,Bool.false_eq_true]
  ring

theorem narrow (q : ℍ) (i : Label) : signed q i ≤ ‖q‖ := by
  have h : signed q i ^ 2 ≤ ‖q‖^2 := by
    rw [← energy]
    have he : signed q i ^ 2 = coord q i.1 ^ 2 := by unfold signed; split <;> ring
    rw [he]
    exact Finset.single_le_sum (f:=fun j => coord q j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  nlinarith [norm_nonneg q]

theorem widest (p : Spin) : ∃ i : Label, ∀ j : Label, signed p.val j ≤ signed p.val i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (signed p.val) Finset.univ_nonempty
  exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩

def label (p : Spin) : Label := (widest p).choose

theorem visible (p : Spin) : 1/2 ≤ signed p.val (label p) := by
  by_contra! h
  have he : ∑ i : Axis, coord p.val i ^ 2 < ∑ _ : Axis, (1/4:ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    have a : coord p.val i < 1/2 := lt_of_le_of_lt
      ((widest p).choose_spec (i,true)) h
    have b : -coord p.val i < 1/2 := lt_of_le_of_lt
      ((widest p).choose_spec (i,false)) h
    nlinarith
  rw [energy,Spin.norm] at he
  norm_num [Axis] at he

theorem separated {p q : Spin} (h : label p = label q) : 1 ≤ dist p (-q) := by
  have ha := visible p
  have hb := visible q
  rw [← h] at hb
  change 1 ≤ dist p.val (-q.val)
  rw [dist_eq_norm,sub_neg_eq_add]
  apply le_trans _ (narrow _ (label p))
  have he : ∀ i : Label, signed (p.val + q.val) i = signed p.val i + signed q.val i := by
    rintro ⟨⟨a,b⟩,c⟩
    cases a <;> cases b <;> cases c <;> simp [signed,coord,neg_add_rev,add_comm]
  rw [he]
  linarith

end Katznelson.Palette
end
