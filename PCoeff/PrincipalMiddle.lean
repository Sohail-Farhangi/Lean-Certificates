module

public import PCoeff.PrincipalPair

/-! # The block between principal letters in top order -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Ports
open Prism
variable {l h : Fin k}

open Barrier
variable {ε : ℝ}

variable {δ : ℝ} {S : Finset (Fin k)}

namespace Principal
variable (T : Principal p x z i j B C ε)
include T

theorem middle :
    ∃ A V, p.top = A ++ j::(V++[i]) := by
  obtain ⟨A,hA⟩ := T.last.top
  have hh := (T.last.valid.2.2 j).1
  rw [hA,List.mem_append,List.mem_singleton] at hh
  obtain ⟨U,V,h⟩ := List.append_of_mem (hh.resolve_right T.ne)
  exact ⟨U,V,by rw [hA,h]; simp⟩

theorem middle_eq (ht : p.top = U ++ j::(V++[i])) (y : Fin k → ℝ) :
    L p y i = L p y j + y j + spanLen V y := by
  have hn := T.last.valid.1
  unfold L
  rw [ht] at hn ⊢
  rw [suffix_position hn]
  have he : U ++ j::(V++[i]) = (U++j::V)++[i] := by simp
  rw [he] at hn ⊢
  rw [suffix_position hn,spanLen_append]
  change spanLen U y + (y j + spanLen V y) = _
  ring

theorem middle_after (ht : p.top = U ++ j::(V++[i])) (hl : l ∈ V) :
    L p x j < L p x l := by
  have hn := T.last.valid.1
  unfold L
  rw [ht] at hn ⊢
  have hm : l ∈ V++[i] := List.mem_append_left _ hl
  have h₀ := List.nodup_cons.mp (List.nodup_append.mp hn).2.1
  have he : l ≠ j := by rintro rfl; exact h₀.1 hm
  have hb : l ∉ U := fun h ↦ hn.disjoint h (List.mem_cons_of_mem _ hm)
  rw [suffix_position hn,position_out _ _ hb,position,ite_eq_right he]
  exact lt_add_of_pos_right _ (add_pos_of_pos_of_nonneg (T.pos _) (position_nonneg _ _ T.pos))

end Principal

end Ports

end Riding

end Defect

end PMix.Fixed
