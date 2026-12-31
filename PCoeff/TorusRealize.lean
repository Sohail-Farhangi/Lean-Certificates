module

public import PCoeff.TorusRoom

/-! # Realizing the two rotation counts without crossing a boundary of the base -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Torus
open PMix.Rauzy PMix.Fixed.Order Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {a b i : Fin k} {A : List (Fin k)}
  {x y z v : Fin k → ℝ} {r s t : ℝ} {u w : List (Fin k)}

variable (h : Axis p a b A A)


def Counts (p : Rows (Fin k)) (a b : Fin k) (A : List (Fin k))
    (m n : ℕ) (w : List (Fin k)) :=
  ∀ z : Fin k → ℝ, p.jump z ⬝ᵥ vector w = gap a b A m n z

include h

theorem realize (hx : ∀ i, 0 < x i) (ht : t ∈ base x)
    (he : t + gap a b A m n x ∈ base x) (hl : m+n ≤ N) :
    ∃ w, w.length ≤ N ∧ (0 < m+n → w ≠ []) ∧ Counts p a b A m n w ∧
      follows p x w t (t + gap a b A m n x) := by
  induction N generalizing m n t with
  | zero =>
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    exact ⟨[],by simp,by simp [hm,hn],by simp [Counts,hm,hn,vector,dotProduct,visits,gap],
      by simp [follows,hm,hn,gap]⟩
  | succ N ih =>
    by_cases h₀ : m+n ≤ N
    · obtain ⟨w,hw,hh⟩ := ih ht he h₀
      exact ⟨w,hw.trans (Nat.le_succ N),hh⟩
    obtain ⟨i,hi⟩ := h.1.top_cover ht
    obtain ⟨hu,hv⟩ := step_room h hx hi he (by omega)
    let u : ℕ := if i = b then 0 else 1
    let v : ℕ := if i = a then 0 else 1
    change u ≤ m at hu
    change v ≤ n at hv
    have hh : 0 < u + v := by
      unfold u v
      split_ifs <;> first | omega | exact (h.2.1 (by grind)).elim
    have hg (y : Fin k → ℝ) :
        gap a b A m n y = p.jump y i + gap a b A (m-u) (n-v) y := by
      rw [letter h]
      change _ = gap a b A u v _ + _
      simp only [gap,Nat.cast_sub hu,Nat.cast_sub hv]
      ring
    have hl' : m-u+(n-v) ≤ N := by omega
    have h' : p.iet x t + gap a b A (m-u) (n-v) x = t + gap a b A m n x := by
      rw [hg,h.1.iet_apply hx hi,add_assoc]
      rfl
    obtain ⟨w,hw,_,hc,hf⟩ := ih (h.1.iet_mem hx hi) (h'.symm ▸ he) hl'
    refine ⟨i::w,by simpa using hw,by simp,fun z ↦ ?_,?_⟩
    · rw [cons_vector i w,dotProduct_add,hc,hg]
      simp [dotProduct,vector,visits]
    rw [follows,← h']
    exact ⟨hi,hf⟩

end Torus

end PMix.Fixed
