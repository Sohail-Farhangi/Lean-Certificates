module

public import PCoeff.StandardArena

/-! # Single-side rotations at a standard representative -/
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


def Spin (p : Rows (Fin k)) (s : Side) :=
  ∃ l n, 0 < n ∧ Walk p l p ∧ List.map Arrow.side l = List.replicate n s

theorem spin (hp : p.Valid) (ht : p = orient s (A++[a]) (a::B)) (hz : B ≠ []) :
    Spin p s := by
  have hn := (hp.losing s).1
  rw [ht,losing_orient] at hn
  have ha : a ∉ B.reverse := by simpa using (List.nodup_cons.mp hn).1
  refine ⟨arrows s a B.reverse,B.reverse.length,by simpa using List.length_pos_iff.mpr hz,?_,arrows_sides _ _ _⟩
  rw [ht]
  simpa using walk_run s a A [] [] B.reverse (by simp) (by simp) ha

theorem standard_spins (hp : Suspend.Standard p) : Spin p .top ∧ Spin p .bottom := by
  obtain ⟨hp,a,b,U,V,_,ht,hb⟩ := hp
  constructor
  · apply spin (a:=b) (A:=a::U) (B:=V++[a]) hp _ (by simp)
    cases p
    exact congrArg₂ Rows.mk ht hb
  apply spin (a:=a) (A:=b::V) (B:=U++[b]) hp _ (by simp)
  cases p
  exact congrArg₂ Rows.mk ht hb

end Order

end PMix.Fixed
