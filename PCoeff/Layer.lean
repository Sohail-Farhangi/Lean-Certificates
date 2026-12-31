module

public import PCoeff.PairCost
public import PCoeff.PrefixCost
public import PCoeff.FiniteBound

/-! # A stopping layer with an independent forward and reverse estimate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Radial
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Law ι} {L : ℝ}

open Correlation
variable {d n : ℕ} {x : ι → Space d} {C H U S b A : ℝ}


structure Layer (P : Law ι) (x : ι → Space d) (C H U S b L A : ℝ) (n : ℕ) where
  cut : Cut P
  stop : Set ι
  saved : ∀ a i, cut.put a i ∈ stop ↔ a ∈ stop
  wt : ∀ a ∈ stop, cut.weight a ≤ L
  y : ι → Space d
  v : ι → Space d
  sy : Slice y H U
  sv : Slice v H U
  fy : ∀ j < n, Face P y (rad j) ((2:ℝ)^j*A)
  fv : ∀ j < n, Face P v (rad j) ((2:ℝ)^j*A)
  branch : ∀ a ∈ stop, Nonempty
    (Branch y (v a) (fun i j ↦ test x b (cut.put a i) (cut.put a j)) C S b)
namespace Layer
variable (T : Layer P x C H U S b L A n)


def pairs := T.cut.piece T.stop (test x b)
def D := T.cut.kernel T.stop (test x b)

theorem pairs_nn (i j : ι) : 0 ≤ T.pairs i j := by
  unfold pairs Cut.piece
  split
  · exact (test_mem _ _ _ _).1
  exact le_rfl

theorem D_mem (a i j : ι) : T.D a i j ∈ Icc (0:ℝ) 1 := by
  unfold D Cut.kernel
  split
  · exact test_mem _ _ _ _
  simp

theorem D_symm (a i j : ι) : T.D a i j = T.D a j i := by
  unfold D Cut.kernel
  rw [test_symm]

theorem active (a : ι) :
    (∀ i j, T.D a i j = 0) ∨ Nonempty (Branch T.y (T.v a) (T.D a) C S b) := by
  by_cases ha : a ∈ T.stop
  · right
    have he : T.D a =
        fun i j ↦ test x b (T.cut.put a i) (T.cut.put a j) := by
      funext i j
      simp [D,Cut.kernel,ha]
    rw [he]
    exact T.branch a ha
  exact Or.inl fun i j ↦ by simp [D,Cut.kernel,ha]

end Layer

end Radial

end PMix.Fixed
