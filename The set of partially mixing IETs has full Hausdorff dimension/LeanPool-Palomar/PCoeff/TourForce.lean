module

public import PCoeff.TourAvoid

/-! # Successive avoidance of finitely many forbidden width relations -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Suspend
variable {s : Side} {y z : Fin k → ℝ}

variable {F : (Fin k → ℝ) →ₗ[ℝ] ℝ}


theorem pull_ne (h : Walk p l q) (hf : F ≠ 0) :
    F.comp (Matrix.toLin' (product ℝ l)) ≠ 0 := by
  intro he
  apply hf
  apply LinearMap.ext
  intro x
  have hx := DFunLike.congr_fun he (undo l x)
  change F (product ℝ l *ᵥ undo l x) = 0 at hx
  rw [cancel h] at hx
  exact hx

theorem Axis.force (h : Axis p a b A B) (hf : F ≠ 0) :
    ∃ l, Walk p l p ∧ ∀ x : Fin k → ℝ, (∀ i, 0 < x i) → F (product ℝ l *ᵥ x) ≠ 0 := by
  obtain ⟨l,hl,he⟩ := h.detect hf
  obtain ⟨v,hv,hf'⟩ := h.avoid_one (F:=F.comp (Matrix.toLin' (product ℝ l))) he
  refine ⟨_,hl.append hv,fun x hx ↦ ?_⟩
  rw [product_append,← mulVec_mulVec]
  exact hf' x hx

theorem Axis.force_all (h : Axis p a b A B) (S : Finset ((Fin k → ℝ) →ₗ[ℝ] ℝ))
    (hn : ∀ F ∈ S, F ≠ 0) (hl : Walk p l p) :
    ∃ v, Walk p v p ∧ ∀ F ∈ S, ∀ x : Fin k → ℝ, (∀ i, 0 < x i) →
      F (product ℝ (l++v) *ᵥ x) ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[],Walk.nil _,by simp⟩
  | @insert F S _ ih =>
    obtain ⟨v,hv,he⟩ := ih (fun G hG ↦ hn G (Finset.mem_insert_of_mem hG))
    obtain ⟨w,hw,hf⟩ := h.force (pull_ne (hl.append hv) (hn F (by simp)))
    refine ⟨_,hv.append hw,fun G hG x hx ↦ ?_⟩
    rw [← List.append_assoc,product_append,← mulVec_mulVec]
    rcases Finset.mem_insert.mp hG with rfl|hG
    · exact hf x hx
    exact he G hG _ (hw.product_pos hx)

end Order

end PMix.Fixed
