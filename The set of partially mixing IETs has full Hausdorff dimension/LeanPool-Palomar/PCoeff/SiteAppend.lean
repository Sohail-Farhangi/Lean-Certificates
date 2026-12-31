module

public import PCoeff.Site
public import Mathlib.Data.List.OfFn

/-! # Splitting at an arbitrary scheduled boundary -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Site
variable {D : ι → Site α} {e : ι → ℝ} {x : Choices D} {l : List ι}


theorem as_list (D : ι → Site α) (x : Choices D) (l m : List ι) :
    List.ofFn (run D x (l ++ m)) = List.ofFn (run D x l) ++ List.ofFn (run D x m) := by
  induction l with
  | nil =>
    rw [List.nil_append]
    have he : List.ofFn (run D x []) = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [List.length_ofFn]
      rfl
    rw [he,List.nil_append]
  | cons i l ih =>
    have he : ∀ l, List.ofFn (run D x (i :: l)) =
        List.ofFn ((D i).word (x i)) ++ List.ofFn (run D x l) :=
      fun l ↦ List.ofFn_fin_append ((D i).word (x i)) (run D x l)
    rw [List.cons_append,he,he,ih,List.append_assoc]

theorem congr_word {β : Sort*} (f : ∀ {q}, Word α q → β) {m n : ℕ} {u : Word α m}
    {v : Word α n} (h : List.ofFn u = List.ofFn v) : f u = f v := by
  have he := congrArg List.length h
  simp only [List.length_ofFn] at he
  subst n
  exact congrArg f (List.ofFn_injective h)

theorem run_append {β : Sort*} (f : ∀ {q}, Word α q → β)
    (x : Choices D) (l m : List ι) :
    f (run D x (l ++ m)) = f (Fin.append (run D x l) (run D x m)) := by
  apply congr_word
  rw [as_list,List.ofFn_fin_append]

end Site

end Radial

end PMix.Fixed
