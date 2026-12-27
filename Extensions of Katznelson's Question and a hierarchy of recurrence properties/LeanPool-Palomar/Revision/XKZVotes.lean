module
public import Revision.XKZAverage

/-! A random binary mask gives an unambiguous majority outside a set
of relative size at most 1/L. This uses the same finite anti-concentration
estimate as the geometric part of the certificate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hamming FiniteRotation
variable {m : ℕ}
def lights (v : Word m 2) := univ.filter fun i => v i = 1
def gap (v : Word m 2) : ℤ := 2 * ((lights v).card:ℤ) - m
def majority (v : Word m 2) : ZMod 2 := if 0 < gap v then 1 else 0

theorem inject : Injective (lights (m:=m)) := by
  intro v u h
  funext i
  have e : (i ∈ lights v) ↔ i ∈ lights u := by rw [h]
  simp [lights] at e
  exact (show ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b by decide) _ _ e

theorem votes (v : Word m 2) (R : ℕ) :
    #{u : Word m 2 | |gap (v+u)| ≤ (R:ℤ)} ≤ (4*R+1)*m.choose (m/2) := by
  let s := univ.filter fun u : Word m 2 => |gap (v+u)| ≤ (R:ℤ)
  let f := fun u => lights (v+u)
  have hf : Injective f := fun _ _ h => add_left_cancel (inject h)
  let g := fun t : Finset (Fin m) => 2 * (t.card:ℝ) - m
  have hr : Rises g := by
    intro S T hs
    have h : (S.card:ℝ)+1 ≤ T.card := by exact_mod_cast Finset.card_lt_card hs
    dsimp [g]
    linarith
  have h := rise_count hr R (s.image f) (by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    have hv := (mem_filter.mp hu).2
    unfold gap at hv
    dsimp [f,g]
    exact_mod_cast hv)
  rw [Finset.card_image_of_injective _ hf, Fintype.card_fin] at h
  exact h

theorem few (v : Word m 2) {R L : ℕ} (hm : (4*R+1)^2 * L^2 ≤ m/2+1) :
    #{u : Word m 2 | |gap (v+u)| ≤ (R:ℤ)} * L ≤ Fintype.card (Word m 2) := by
  rw [show Fintype.card (Word m 2) = 2^m by simp [Word,ZMod.card]]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow]
  apply resample_save hm
  rw [mul_comm (2^m)]
  exact Nat.mul_le_mul_right _ (votes v R)

end Katznelson.Correspondence.Kriz
end
