module

public import PMix.Stairs
public import PMix.Stage

/-! # An exact obstruction to a potential with letterwise increments -/
@[expose] public section
noncomputable section
open Finset Matrix
open scoped Matrix
namespace PMix.Rauzy

variable {d : ℕ} {p q : Rows (Fin d)} {x y : Fin d → ℝ}
  {v : List (Arrow (Fin d))} {F : ℝ → ℝ}

theorem sum_visits (w : List (Fin d)) (f : Fin d → ℝ) :
    (w.map f).sum = ∑ i, f i * visits w i := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [List.map_cons,List.sum_cons,visits_cons,Int.cast_add,Int.cast_ite,Int.cast_one,
      Int.cast_zero,mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq,
      mem_univ,ite_true,ih]

def increments (p : Rows (Fin d)) (x : Fin d → ℝ) (F : ℝ → ℝ) (i : Fin d) :=
  F (p.iet x (position p.top x i)) - F (position p.top x i)

theorem Letterwise.diff (hf : Letterwise p x F) (hx : ∀ i, 0 < x i)
    {i : Fin d} {t : ℝ} (ht : t ∈ piece p.top x i) :
    F (p.iet x t) - F t = increments p x F i :=
  hf i t ht _ ⟨le_rfl,lt_add_of_pos_right _ (hx i)⟩

theorem Walk.sum_letterwise (h : Walk p v q) (hp : p.Valid) (hw : Widths v x y)
    (hf : Letterwise p x F) {i : Fin d} {t : ℝ} (ht : t ∈ piece q.top y i) :
    F (q.iet y t) - F t = (increments p x F ᵥ* product ℝ v) i := by
  have he := h.excursion hp hw ht
  have hh := he.sum (fun a ↦ F (p.iet x a) - F a) (increments p x F)
    (fun _ _ h₀ ↦ hf.diff hw.positive h₀)
  change (∑ j ∈ range (itinerary v i).length,
    (F (p.iet x ((p.iet x)^[j] t)) - F ((p.iet x)^[j] t))) = _ at hh
  simp_rw [← Function.iterate_succ_apply'] at hh
  rw [sum_range_sub (fun j ↦ F ((p.iet x)^[j] t)),he.arrival,
    Function.iterate_zero_apply,sum_visits] at hh
  simp only [itinerary_visits,cast_product] at hh
  exact hh

end PMix.Rauzy
