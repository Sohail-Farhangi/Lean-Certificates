module

public import PCoeff.Spin
public import PCoeff.FlagFee

/-! # Complete turns price every noninitial label -/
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

variable {s : Side}


def Sweep (p : Rows (Fin k)) (l : List (Arrow (Fin k))) :=
  ∀ s : Side, ∀ i, (p.losing s).head? ≠ some i → ∃ e ∈ l, e.side = s ∧ e.loser = i

theorem sweep_one (hp : p.Valid) (ht : p = orient s (A++[a]) (a::B)) :
    ∃ l, Walk p l p ∧ ∀ i, (p.losing s).head? ≠ some i →
      ∃ e ∈ l, e.side = s ∧ e.loser = i := by
  have hn := (hp.losing s).1
  rw [ht,losing_orient] at hn
  have ha : a ∉ B.reverse := by simpa using (List.nodup_cons.mp hn).1
  refine ⟨arrows s a B.reverse,?_,fun i hi ↦ ?_⟩
  · rw [ht]
    simpa using walk_run s a A [] [] B.reverse (by simp) (by simp) ha
  have hm := (hp.losing s).2 i
  rw [ht,losing_orient] at hi hm
  have hh : i ∈ B := (List.mem_cons.mp hm).resolve_left fun h ↦ hi (by rw [h];rfl)
  exact ⟨⟨s,a,i⟩,List.mem_map.mpr ⟨i,List.mem_reverse.mpr hh,rfl⟩,rfl,rfl⟩

end Order

end PMix.Fixed
