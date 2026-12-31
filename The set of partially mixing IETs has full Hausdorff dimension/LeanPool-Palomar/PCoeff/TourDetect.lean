module

public import PCoeff.TourInterlude
public import PCoeff.TourExtreme

/-! # Detecting any nonzero functional at the extreme winner -/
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


theorem expand_atom (x : Fin k → ℝ) : ∑ i, x i • atom i = x := by
  ext j
  simp [Finset.sum_apply,atom]

theorem nonzero_atom (h : F ≠ 0) : ∃ i, F (atom i) ≠ 0 := by
  by_contra! h'
  apply h
  apply LinearMap.ext
  intro x
  change F x = 0
  rw [← expand_atom x,map_sum]
  simp [h']

theorem Axis.detect (h : Axis p a b A B) (hf : F ≠ 0) :
    ∃ l, Walk p l p ∧ F (product ℝ l *ᵥ atom b) ≠ 0 := by
  by_cases hh : F (atom b) = 0
  · obtain ⟨i,hi⟩ := nonzero_atom hf
    have hib : i ≠ b := by rintro rfl; contradiction
    obtain ⟨ht,hb⟩ := h.1.2.2 i
    rw [h.2.2.1,← List.cons_append] at ht
    rw [h.2.2.2] at hb
    obtain ⟨U,V,he⟩ := List.append_of_mem ((List.mem_cons.mp hb).resolve_left hib)
    obtain ⟨l,hl,c,hc⟩ := interlude (B:=U) (V:=V) h.1 (A:=a::A) (a:=b) h.2.2.1
      (by rw [h.2.2.2,he]) ((List.mem_append.mp ht).resolve_right (by simpa using hib))
    exact ⟨l,hl,by simp [hc,hh,hi]⟩
  exact ⟨[],Walk.nil p,by simpa [product]⟩

end Order

end PMix.Fixed
