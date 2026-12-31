module

public import PCoeff.TrailCuts

/-! # Absence of a reading outside S forces S to be an initial block -/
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


def hidden (A : List (Fin k)) (S : Finset (Fin k)) :=
  ∀ i ∈ S, ∀ j ∉ S, position A (Pi.single j 1) i ≠ 1

theorem hidden.block (hh : hidden A S) (hn : A.Nodup)
    (hf : ∀ m, m ∈ A) (hi : i ∉ S) :
    ∃ j, ∀ z : Fin k → ℝ, position A z j = ∑ m ∈ S, z m := by
  obtain ⟨U,j,V,rfl,hj,hu⟩ := first_gap (A:=A) ⟨i,hf _,hi⟩
  have he : U.toFinset = S := by
    ext m
    rw [List.mem_toFinset]
    refine ⟨hu m,?_⟩
    intro hm
    by_contra h
    apply hh m hm j hj
    have hv := position_out (j::V) (Pi.single j 1) h
    have he' : m ≠ j := fun e ↦ hj (e ▸ hm)
    rw [hv,position,ite_eq_right he',Pi.single_eq_same]
    have h₀ : ∀ L : List (Fin k), j ∉ L → position L (Pi.single j 1) m = 0 := by
      intro L hn'
      rw [position_congr (y:=0) (fun o ho ↦ Pi.single_eq_of_ne
        (show o ≠ j from fun h ↦ hn' (h ▸ ho)) _)]
      exact map_zero (readFlag L m)
    have hd := List.nodup_cons.mp (List.nodup_append.mp hn).2.1
    rw [h₀ V hd.1,add_zero,spanLen,← List.sum_toFinset _ (List.nodup_append.mp hn).1]
    simp [Pi.single_apply,show j ∉ U from fun h ↦ hj (hu _ h)]
  exact ⟨j,fun z ↦ by rw [suffix_position hn,spanLen,
    ← List.sum_toFinset _ (List.nodup_append.mp hn).1,he]⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
