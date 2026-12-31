module

public import PCoeff.TourPowers
public import PCoeff.FlagSwept

/-! # An explicit full turn with both flag and matrix information -/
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

theorem sweep_full (hp : p.Valid) (ht : p = orient s (A++[a]) (a::B)) :
    ∃ l, growsAt p a B 1 l ∧ ∀ i, (p.losing s).head? ≠ some i →
      ∃ e ∈ l, e.side = s ∧ e.loser = i := by
  have hn := (hp.losing s).1
  rw [ht,losing_orient] at hn
  have ha : a ∉ B.reverse := by simpa using (List.nodup_cons.mp hn).1
  refine ⟨arrows s a B.reverse,⟨?_,?_⟩,fun i hi ↦ ?_⟩
  · rw [ht]
    simpa using walk_run s a A [] [] B.reverse (by simp) (by simp) ha
  · intro x
    rw [run_apply _ ha,show spanLen B.reverse x = spanLen B x by simp [spanLen]]
    simp
  have hm := (hp.losing s).2 i
  rw [ht,losing_orient] at hi hm
  have hh : i ∈ B := (List.mem_cons.mp hm).resolve_left fun h ↦ hi (by rw [h];rfl)
  exact ⟨⟨s,a,i⟩,List.mem_map.mpr ⟨i,List.mem_reverse.mpr hh,rfl⟩,rfl,rfl⟩

end Order

end PMix.Fixed
