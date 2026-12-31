module

public import PCoeff.TourExtreme
public import PCoeff.TourSweep

/-! # A prescribed positive number of turns ending in a full sweep -/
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


theorem growsAt.succ {n : ℕ} (h : growsAt p a A n l) (g : growsAt p a A 1 v)
    (ha : a ∉ A) : growsAt p a A (n+1) (l++v) := by
  refine ⟨h.1.append g.1,fun x ↦ ?_⟩
  have he : spanLen A (product ℝ v *ᵥ x) = spanLen A x := by
    apply spanLen_congr
    intro j hj
    have ht : j ≠ a := fun e ↦ ha (e ▸ hj)
    simp [g.2,atom,ht]
  rw [product_append,← mulVec_mulVec,h.2,he,g.2,Nat.cast_one,Nat.cast_succ,add_mul,one_mul,
    add_comm ((n:ℝ)*_),add_smul,add_assoc]

theorem Axis.adjust (h : Axis p a b A B) (n : ℕ) :
    ∃ l v, growsAt p b (B++[a]) (n+1) l ∧ growsAt p a (A++[b]) 1 v ∧ Sweep p (l++v) := by
  have h₁ : p = orient .top ((a::A)++[b]) (b::(B++[a])) := by
    cases p; exact congrArg₂ Rows.mk h.2.2.1 h.2.2.2
  have h₂ : p = orient .bottom ((b::B)++[a]) (a::(A++[b])) := by
    cases p; exact congrArg₂ Rows.mk h.2.2.1 h.2.2.2
  obtain ⟨u,hu⟩ := h.top_power n
  obtain ⟨l,hl,hl'⟩ := sweep_full h.1 h₁
  obtain ⟨v,hv,hv'⟩ := sweep_full h.1 h₂
  have hn := h.1.2.1
  rw [h.2.2.2] at hn
  refine ⟨_,_,hu.succ hl (List.nodup_cons.mp hn).1,hv,fun s i hi ↦ ?_⟩
  cases s
  · obtain ⟨e,he,hh⟩ := hl' i hi
    exact ⟨e,List.mem_append_left _ (List.mem_append_right _ he),hh⟩
  obtain ⟨e,he,hh⟩ := hv' i hi
  exact ⟨e,List.mem_append_right _ he,hh⟩

end Order

end PMix.Fixed
