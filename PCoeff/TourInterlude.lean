module

public import PCoeff.TourExpose

/-! # Completing an intermediate full turn and returning -/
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


theorem run_fixed (s : Side) (h : a ∉ A) :
    product ℝ (arrows s a A) *ᵥ atom a = atom a := by
  rw [run_apply s h]
  have he : spanLen A (atom a) = spanLen A 0 :=
    spanLen_congr fun j hj ↦ ite_eq_right (show j ≠ a from fun e ↦ h (e ▸ hj))
  have hz : spanLen A (0 : Fin k → ℝ) = 0 := by
    clear h he
    induction A with
    | nil => rfl
    | cons i A ih => simpa [spanLen] using ih
  rw [he,hz,zero_smul,add_zero]

theorem interlude (hp : p.Valid) (ht : p.top = A++[a])
    (hb : p.bottom = a::(B++i::V)) (hi : i ∈ A) :
    ∃ l, Walk p l p ∧ ∃ c : ℝ, product ℝ l *ᵥ atom a = atom a + atom i + c • atom a := by
  obtain ⟨U,W,rfl⟩ := List.append_of_mem hi
  let q : Rows (Fin k) := ⟨(U++i::W)++[a],a::((V++B)++[i])⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := expose hp ht hb
  have hn := hp.1
  rw [ht,List.append_assoc,List.cons_append] at hn
  have hl := (List.nodup_append'.mp hn).2.1
  have hu : i ∉ U := fun h ↦ hn.disjoint h List.mem_cons_self
  have hw := (List.nodup_cons.mp hl).1
  have hr : i ∉ (W++[a]).reverse := by simpa only [List.mem_reverse] using hw
  have hh : Walk q (arrows .bottom i (W++[a]).reverse) q := by
    simpa [q,orient,List.append_assoc] using
      walk_run .bottom i (a::(V++B)) U [] (W++[a]).reverse hu (by simp) hr
  refine ⟨_,(h₁.append hh).append h₂,?_⟩
  rw [product_append,← mulVec_mulVec,run_fixed _ h₄,product_append,← mulVec_mulVec,
    run_apply _ hr,coef (List.nodup_reverse.mpr (List.nodup_cons.mp hl).2),ite_eq_left (by simp),one_smul,run_apply _ h₃]
  exact ⟨_,rfl⟩

end Order

end PMix.Fixed
