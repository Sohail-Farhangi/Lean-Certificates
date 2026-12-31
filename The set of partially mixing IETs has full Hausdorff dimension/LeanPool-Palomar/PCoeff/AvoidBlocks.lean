module

public import PCoeff.CoverExponent
public import PCoeff.Shift

/-! # Blocks avoiding a fixed forbidden list -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Upper
open Real Metric
open scoped Classical
variable {H C r b t : ℝ} {s : Set (Space d)} {ι : Type*} [Fintype ι]

open Pressure
variable {α : Type} {G : Gauge α} {n m : ℕ} {p : ℝ}


def blocks (E : Set (Word α n)) : ∀ m, Set (Word α (m*n))
  | 0 => Set.univ
  | m+1 => Pressure.join _ (blocks E m) E

theorem blocks_mass (hp : p ∈ Icc G.a G.b) (E : Set (Word α n))
    (hb : G.K*G.mass E p ≤ 1) (m : ℕ) : G.mass (blocks E m) p ≤ 1 := by
  induction m with
  | zero =>
    rw [blocks]
    rw [Nat.zero_mul]
    exact (G.sum_zero p).le
  | succ m ih =>
    rw [blocks]
    refine (G.mass_join hp (Nat.succ_mul _ _).symm _ _).trans ?_
    rw [mul_right_comm]
    exact (mul_le_of_le_one_left (G.mass_nn _ _) hb).trans ih

def tail (x : ℕ → α) (j n : ℕ) : Word α n := fun i ↦ x (j + i.val)

theorem tail_blocks (x : ℕ → α) (E : Set (Word α n))
    (h : ∀ j, tail x j n ∈ E) (m : ℕ) : tail x 0 (m*n) ∈ blocks E m := by
  induction m with
  | zero => exact Set.mem_univ _
  | succ m ih =>
    rw [blocks]
    refine ⟨(Nat.succ_mul _ _).symm,_,ih,_,h (m*n),?_⟩
    ext i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp [tail]

end Upper

end Radial

end PMix.Fixed
