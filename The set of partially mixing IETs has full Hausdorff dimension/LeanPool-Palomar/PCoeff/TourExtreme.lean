module

public import PCoeff.TourPowers

/-! # Full tours at the two extreme labels -/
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


theorem Axis.top_power (h : Axis p a b A B) (m : ℕ) :
    ∃ l, growsAt p b (B++[a]) m l := by
  have hn := h.1.2.1
  rw [h.2.2.2] at hn
  have hh := (List.nodup_cons.mp hn).1
  have he : p = orient .top ((a::A)++[b]) (b::(B++[a])) := by
    cases p
    exact congrArg₂ Rows.mk h.2.2.1 h.2.2.2
  apply powers (s:=.top) _ hh
  rw [he]
  simpa using walk_run .top b (a::A) [] [] (B++[a]).reverse (by simp) (by simp) (by simpa only [List.mem_reverse] using hh)

theorem Axis.bot_power (h : Axis p a b A B) (m : ℕ) :
    ∃ l, growsAt p a (A++[b]) m l := by
  have hn := h.1.1
  rw [h.2.2.1] at hn
  have hh := (List.nodup_cons.mp hn).1
  have he : p = orient .bottom ((b::B)++[a]) (a::(A++[b])) := by
    cases p
    exact congrArg₂ Rows.mk h.2.2.1 h.2.2.2
  apply powers (s:=.bottom) _ hh
  rw [he]
  simpa using walk_run .bottom a (b::B) [] [] (A++[b]).reverse (by simp) (by simp) (by simpa only [List.mem_reverse] using hh)

end Order

end PMix.Fixed
