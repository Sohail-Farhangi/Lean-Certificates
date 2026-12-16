module
public import Katznelson.Central

/-! A Sperner bound for inverse images of short intervals. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset
variable {ι : Type} [Fintype ι]

def Rises (g : Finset ι → ℝ) : Prop := ∀ S T, S ⊂ T → g S + 1/2 ≤ g T

def band (R : ℕ) (x : ℝ) := ⌊2 * (x + R)⌋₊

theorem band_lt {R : ℕ} {x : ℝ} (h : |x| ≤ R) : band R x < 4 * R + 1 := by
  have ht : 2*(x+R) < (↑(4*R+1:ℕ):ℝ) := by push_cast; linarith [(abs_le.mp h).2]
  exact (Nat.floor_lt (by linarith [(abs_le.mp h).1])).mpr ht

theorem band_ne {R : ℕ} {x y : ℝ} (h : |x| ≤ R) (hh : x+1/2 ≤ y) :
    band R x ≠ band R y := by
  have h₁ : (band R x:ℝ) ≤ 2*(x+R) :=
    Nat.floor_le (by linarith [(abs_le.mp h).1])
  have h₂ : 2*(y+R) < (band R y:ℝ)+1 := Nat.lt_floor_add_one _
  intro he
  rw [he] at h₁
  linarith

theorem rise_count {g : Finset ι → ℝ} (h : Rises g) (R : ℕ)
    (A : Finset (Finset ι)) (ha : ∀ S ∈ A, |g S| ≤ R) :
    A.card ≤ (4*R+1)*(Fintype.card ι).choose (Fintype.card ι / 2) := by
  classical
  let B (r : ℕ) := A.filter fun S => band R (g S) = r
  have hs (r) : IsAntichain (· ⊆ ·) (B r : Set (Finset ι)) := by
    intro S hS T hT hne hst
    obtain ⟨hs,he⟩ := mem_filter.mp hS
    exact band_ne (ha S hs) (h S T (Finset.ssubset_iff_subset_ne.mpr ⟨hst,hne⟩))
      (he.trans (mem_filter.mp hT).2.symm)
  have hu : A ⊆ (range (4*R+1)).biUnion B := fun S hS =>
    mem_biUnion.mpr ⟨_,mem_range.mpr (band_lt (ha S hS)),mem_filter.mpr ⟨hS,rfl⟩⟩
  apply (card_le_card hu).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := range (4*R+1)) (fun i _ => (hs i).sperner)

end Katznelson.FiniteRotation
end
