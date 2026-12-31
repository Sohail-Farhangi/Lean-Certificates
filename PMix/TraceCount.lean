module

public import PMix.TracePeriod

/-! # Countable shifts along two strip functions -/
@[expose] public section
noncomputable section
namespace PMix.Trace
open Set MeasureTheory Filter
open scoped Topology

variable {α : Type*} {f g : ℝ → α} {a b c : ℝ}

theorem Change.countable (h : Change f a b c) (g : ℝ → α) :
    {d | agrees f g a c d}.Countable := by
  let E (q : ℚ) := {d : ℝ | agrees f g a c d ∧ d ∈ Ioo (q:ℝ) (q+(c-b))}
  have hs (q) : (E q).Subsingleton := by
    rintro x ⟨hx,hx₁,hx₂⟩ y ⟨hy,hy₁,hy₂⟩
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · linarith only [h.spacing hx hy hxy,hx₁,hy₂]
    · exact hxy
    · linarith only [h.spacing hy hx hxy,hy₁,hx₂]
  apply (countable_iUnion (fun q ↦ (hs q).countable)).mono
  intro d hd
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show d-(c-b) < d by linarith [h.2.1])
  exact mem_iUnion.mpr ⟨q,hd,hq',by linarith⟩


def shifts (f g : ℝ → α) : Set ℝ :=
  ⋃ a : ℚ, ⋃ b : ℚ, ⋃ c : ℚ, {d | Change f a b c ∧ agrees f g a c d}

theorem shifts_countable (f g : ℝ → α) : (shifts f g).Countable := by
  refine countable_iUnion fun a ↦ countable_iUnion fun b ↦ countable_iUnion fun c ↦ ?_
  by_cases h : Change f a b c
  · exact (h.countable g).mono fun d hd ↦ hd.2
  simp [h]

end PMix.Trace
