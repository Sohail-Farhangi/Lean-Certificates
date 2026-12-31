module

public import PCoeff.FogDetect
public import PCoeff.HingeFan

/-! # First missing label in a complete order -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}


theorem first_gap (h : ∃ i ∈ A, i ∉ S) :
    ∃ U j V, A = U++j::V ∧ j ∉ S ∧ ∀ m ∈ U, m ∈ S := by
  induction A with
  | nil => simp at h
  | cons a A ih =>
    by_cases ha : a ∈ S
    · obtain ⟨m,hm,hn⟩ := h
      have he : m ≠ a := fun e ↦ hn (e ▸ ha)
      obtain ⟨U,j,V,rfl,hj,hu⟩ := ih ⟨m,(List.mem_cons.mp hm).resolve_left he,hn⟩
      refine ⟨a::U,j,V,rfl,hj,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|h'
      · exact ha
      exact hu _ h'
    exact ⟨[],a,A,rfl,ha,by simp⟩

theorem read_one (hn : A.Nodup) (hi : i ∈ A) :
    position A (Pi.single j 1) i = 0 ∨ position A (Pi.single j 1) i = 1 := by
  obtain ⟨U,V,rfl,hb⟩ := List.eq_append_cons_of_mem hi
  rw [suffix_position hn,spanLen,← List.sum_toFinset _ (List.nodup_append.mp hn).1]
  by_cases h : j ∈ U <;> simp [Pi.single_apply,h]

end Strand

end Hinge

end Prism
end PMix.Fixed
