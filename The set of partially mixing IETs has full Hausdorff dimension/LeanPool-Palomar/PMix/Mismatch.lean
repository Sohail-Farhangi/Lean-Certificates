module

public import PMix.ExactName
public import PMix.Consequences

/-! # A large-time discrepancy controls discrepancies at all earlier return clocks -/
@[expose] public section
noncomputable section
open PMix.Rauzy MeasureTheory Set
open scoped Classical
namespace PMix.Cuts

def failAt (T f : ℝ → ℝ) (n : ℕ) :=
    {y : ℝ | f (T^[n] y) ≠ f y}

namespace Clock
variable {d : ℕ} {p : Rows (Fin d)} {x : Fin d → ℝ} {h : Fin d → ℕ}
    {T f : ℝ → ℝ} {t : ℝ} {n a : ℕ}

def bad (p : Rows (Fin d)) (x : Fin d → ℝ) (h : Fin d → ℕ)
    (T f : ℝ → ℝ) (n : ℕ) :=
  (Finset.range n).filter fun a ↦ ¬ Agrees p x h T f n a

theorem error_point (C : Clock p x h T f) (hf : FreeCuts p x) (ht : t ∈ base x)
    (I : Fin d) (ha : a + h I < n)
    (hm : T^[a] t ∈ failAt T f (h I)) :
    a ∈ bad p x h T f n ∨ a+h I ∈ bad p x h T f n := by
  by_contra! he
  have ha' : a < n := by omega
  have h₁ : Agrees p x h T f n a := by
    by_contra h₀
    exact he.1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha',h₀⟩)
  have h₂ : Agrees p x h T f n (a+h I) := by
    by_contra h₀
    exact he.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,h₀⟩)
  let u := position p.top x I
  have hu : u ∈ piece p.top x I := ⟨le_rfl,lt_add_of_pos_right _ (C.width I)⟩
  have hv := piece_subset_base C.valid.1 (fun j ↦ (C.valid.2.2 j).1) C.width I hu
  have hw := C.valid.iet_mem C.width hu
  apply hm
  rw [← Function.iterate_add_apply,Nat.add_comm (h I) a,C.constant hf ha h₂ ht hv,
    Function.iterate_add_apply,C.arrival _ _ hu,C.constant hf ha' h₁ hw ht]

end Clock
end PMix.Cuts
