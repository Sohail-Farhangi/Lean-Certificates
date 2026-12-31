module

public import PCoeff.TourExtreme

/-! # Widths on the two complementary rows at a standard pair -/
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


theorem Axis.upper (h : Axis p a b A B) (x : Fin k → ℝ) :
    Suspend.up p x b = spanLen (B++[a]) x := by
  have hn := h.1.1
  rw [h.2.2.1,← List.cons_append] at hn
  have he : b ∉ a::A := fun h ↦ hn.disjoint h List.mem_cons_self
  rw [Suspend.up,h.2.2.1,← List.cons_append,position_at _ _ he]
  have he' : spanLen A x = spanLen B x := (h.perm.map x).sum_eq
  rw [spanLen_append]
  simp [spanLen] at he' ⊢
  linarith

theorem Axis.flip (h : Axis p a b A B) : Axis ⟨p.bottom,p.top⟩ b a B A :=
  ⟨⟨h.1.2.1,h.1.1,fun i ↦ (h.1.2.2 i).symm⟩,h.2.1.symm,h.2.2.2,h.2.2.1⟩

theorem Axis.lower (h : Axis p a b A B) (x : Fin k → ℝ) :
    dn p x a = -spanLen (A++[b]) x :=
  congrArg Neg.neg (h.flip.upper x)

end Order

end PMix.Fixed
