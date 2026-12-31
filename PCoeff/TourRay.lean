module

public import PCoeff.TourCap
public import PCoeff.TourMiddle

/-! # Ratios of loop products realize all coordinate transvections -/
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

open PMix.Fixed.Edge Suspend

variable (h : Axis p a b A B)

open PMix.Wedge Absolute.Frame
variable {m : ℕ} {t : ℝ}


include h

theorem Axis.interior_ray (hi : i ≠ b) (m : ℕ) :
    ∃ l, Walk p l p ∧ product ℝ l = bend (form p) (axis i) m * cap p b := by
  obtain ⟨ht,hb⟩ := h.1.2.2 i
  rw [h.2.2.1,← List.cons_append] at ht
  rw [h.2.2.2] at hb
  obtain ⟨U,V,he⟩ := List.append_of_mem ((List.mem_cons.mp hb).resolve_left hi)
  rw [← h.cap_eq,he]
  exact middle_ray h.1 (A:=a::A) h.2.2.1 (by rw [h.2.2.2,he])
    ((List.mem_append.mp ht).resolve_right (by simpa using hi)) m

theorem Axis.ray (i : Fin k) :
    ∃ (l v : List (Arrow (Fin k))) (t : ℝ), Walk p l p ∧ Walk p v p ∧ t ≠ 0 ∧
      product ℝ l = bend (form p) (axis i) t * product ℝ v := by
  obtain ⟨l,hl,he⟩ := h.top_ray 1
  rw [Nat.cast_one] at he
  by_cases hi : i = b
  · exact ⟨l,[], -1,hl,.nil _,by norm_num,by rw [hi,he]; simp [product]⟩
  obtain ⟨v,hv,he'⟩ := h.interior_ray hi 1
  exact ⟨v,l,1,hv,hl,one_ne_zero,by rw [he',he,Nat.cast_one]; rfl⟩

end Order

end PMix.Fixed
