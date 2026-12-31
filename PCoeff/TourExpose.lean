module

public import PCoeff.TourAction

/-! # Reading one coefficient and exposing a chosen winner -/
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


theorem coef (hn : A.Nodup) (i : Fin k) :
    spanLen A (atom i) = if i ∈ A then 1 else 0 := by
  rw [spanLen, ← List.sum_toFinset _ hn]
  change (∑ j ∈ A.toFinset, if j=i then (1:ℝ) else 0) = _
  simp

theorem expose (hp : p.Valid) (ht : p.top = A++[a])
    (hb : p.bottom = a::(B++i::V)) :
    let q : Rows (Fin k) := ⟨A++[a],a::((V++B)++[i])⟩
    Walk p (arrows .top a V.reverse) q ∧
    Walk q (arrows .top a (B++[i]).reverse) p ∧
    a ∉ V.reverse ∧ a ∉ (B++[i]).reverse := by
  have hn := hp.2.1
  rw [hb] at hn
  have h := (List.nodup_cons.mp hn).1
  simp at h
  have hv : a ∉ V := h.2.2
  have hw : a ∉ B++[i] := by simp [h.1,h.2.1]
  have he : p = orient .top (A++[a]) (a::(B++i::V)) := by
    cases p; exact congrArg₂ Rows.mk ht hb
  rw [he]
  refine ⟨?_,?_,by simp [hv],by simpa only [List.mem_reverse] using hw⟩
  · simpa [List.append_assoc,orient] using
      walk_run .top a A [] (B++[i]) V.reverse (by simp) hw (by simp [hv])
  · simpa [List.append_assoc,orient] using
      walk_run .top a A [] V (B++[i]).reverse (by simp) hv (by simpa only [List.mem_reverse] using hw)

end Order

end PMix.Fixed
