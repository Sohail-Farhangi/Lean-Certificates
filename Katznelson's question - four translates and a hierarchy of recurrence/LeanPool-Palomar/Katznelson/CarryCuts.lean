module
public import Katznelson.CarryPlaces

/-! The at most 60 low thresholds and the end of the digit. Cost ≤ 61M, even without an additive rounding allowance. -/
@[expose] public section
noncomputable section
namespace Katznelson.Carry
open Finset

abbrev Cuts := Option (Bool × Slot × Fin 3)

def threshold (q lo hi : ℤ) : Cuts → ℤ
  | none => q
  | some (b,j,r) =>
    let w := width (if b then hi else lo) j
    if r.val = 0 then w else if r.val = 1 then cut q j else q-w

def zone (q lo hi : ℤ) (M : ℕ) : Finset ℤ :=
  univ.image (fun u : Cuts × Fin M => threshold q lo hi u.1 - (u.2.val : ℤ) - 1)

theorem zone_size (q lo hi : ℤ) (M : ℕ) :
    (zone q lo hi M).card ≤ 61*M := by
  exact card_image_le.trans (by simp [Cuts,Slot])

theorem clear_zone {q lo hi u : ℤ} {M : ℕ} (hu : u < q) (h : u ∉ zone q lo hi M) :
    u + M < q ∧ lowTag q lo hi (u+M) = lowTag q lo hi u := by
  have avoid (z : Cuts) (a : u < threshold q lo hi z) (b : threshold q lo hi z ≤ u+M) :
      False := by
    let i : Fin M := ⟨(threshold q lo hi z-u-1).toNat,by omega⟩
    apply h
    unfold zone
    rw [mem_image]
    refine ⟨(z,i),?_,?_⟩
    · simp only [mem_univ]
    change threshold q lo hi z - (i.val:ℤ) - 1 = u
    dsimp [i]; omega
  refine ⟨lt_of_not_ge (fun e => avoid none hu e),?_⟩
  funext ⟨b,c⟩ j
  cases b
  · change paint q (if c then hi else lo) (u+M) j = paint q (if c then hi else lo) u j
    by_contra he
    rcases shifted (Ne.symm he) (by omega) with r|r|r
    · exact avoid (some (c,j,0)) r.1 r.2
    · exact avoid (some (c,j,1)) r.1 r.2
    exact avoid (some (c,j,2)) r.1 r.2
  rfl

end Katznelson.Carry
end
