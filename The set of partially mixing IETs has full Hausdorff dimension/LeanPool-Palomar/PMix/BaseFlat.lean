module

public import PMix.Increments
public import PMix.LatticeWalk

/-! # Flat on one induced base implies flat everywhere -/
@[expose] public section
noncomputable section
open Finset Matrix PMix.Window
open scoped Matrix
namespace PMix.Rauzy

variable {d : ℕ} {p q : Rows (Fin d)} {x y : Fin d → ℝ}
  {v : List (Arrow (Fin d))} {F : ℝ → ℝ}

theorem Walk.increments_zero (h : Walk p v q) (hp : p.Valid) (hw : Widths v x y)
    (hf : Letterwise p x F) (hu : ∀ t ∈ base y, F t = F 0) :
    increments p x F = 0 := by
  have hy := (h.width_iff.mp hw).1
  have hq := h.valid hp
  have he : increments p x F ᵥ* product ℝ v = 0 := by
    funext i
    have ht : position q.top y i ∈ piece q.top y i :=
      ⟨le_rfl,lt_add_of_pos_right _ (hy i)⟩
    rw [← h.sum_letterwise hp hw hf ht,hu _ (hq.iet_mem hy ht),
      hu _ (piece_subset_base hq.1 (fun j ↦ (hq.2.2 j).1) hy i ht),sub_self,Pi.zero_apply]
  rw [← undo_vec (increments p x F) (h.product_isUnit ℝ),he,zero_vecMul]

theorem Walk.flat (h : Walk p v q) (hp : p.Valid) (hw : Widths v x y)
    (hf : Letterwise p x F) (hu : ∀ t ∈ base y, F t = F 0) :
    ∀ t ∈ base x, F t = F 0 := by
  have he := h.increments_zero hp hw hf hu
  have hm : ∀ t ∈ base x, F (p.iet x t) = F t := by
    intro t ht
    obtain ⟨i,hi⟩ := hp.top_cover ht
    exact sub_eq_zero.mp ((hf.diff hw.positive hi).trans (congrFun he i))
  intro t ht
  obtain ⟨i,k,_,u,hu',rfl⟩ := h.reach hp hw ht
  have hq := h.valid hp
  have hb := piece_subset_base hq.1 (fun j ↦ (hq.2.2 j).1) (h.width_iff.mp hw).1 i hu'
  have hh := h.base_subset hp hw hb
  suffices ∀ m : ℕ, F ((p.iet x)^[m] u) = F 0 from this k
  intro m
  induction m with
  | zero => exact hu u hb
  | succ m ih =>
    rw [Function.iterate_succ_apply',hm _ ((hp.iet_mapsTo hw.positive).iterate m hh),ih]

end PMix.Rauzy
