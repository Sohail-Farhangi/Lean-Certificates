module

public import PCoeff.PlantPatch

/-! # Extending a single observed return by long patches on both sides -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Radial.Plant
open Tape PMix.Window Beds
variable {α : Type} {i j l : ℤ} (Y : ℤ → Bundle α)


theorem surround (t : ℤ) (N : ℕ) :
    ∃ n m : ℕ, N ≤ n ∧ N ≤ m ∧ ∃ i j,
      patch Y i j = List.ofFn (Fin.append
        (Fin.append (part (unroll Y) (t-n) n) (part (unroll Y) t 1))
        (part (unroll Y) (t+1) m)) := by
  let b := t.natAbs+N+1
  let i := -(b:ℤ)
  let j := b+b
  have hl : seam Y i ≤ -(b:ℤ) := far_left Y b
  have hr : (b:ℤ) ≤ seam Y (i+j) := by
    rw [show i+(j:ℤ) = b by unfold i j; omega]
    exact far_right Y b
  let n := (t-seam Y i).toNat
  let m := (seam Y (i+j)-t-1).toNat
  have hb : b = t.natAbs+N+1 := rfl
  have h₁ : t = seam Y i + n := by unfold n; omega
  have h₂ : (patch Y i j).length = n+1+m := by
    have hh := seams Y i j
    unfold m
    omega
  refine ⟨n,m,by omega,by unfold m; omega,i,j,?_⟩
  have he := (unroll_patch Y i j).symm
  rw [h₂,part_add,part_add] at he
  rw [show t-n = seam Y i by omega,show t+1 = seam Y i+↑(n+1:ℕ) by omega,h₁]
  exact he

end Radial.Plant

end PMix.Fixed
