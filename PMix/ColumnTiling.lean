module

public import PMix.TowerLoss
public import Mathlib.Data.Finset.Sigma

/-! # A larger column tiled by smaller columns, with physical offsets -/
@[expose] public section
noncomputable section
open PMix.Tower Finset
open scoped Classical
namespace PMix.Columns

structure Tiling {A : Type*} (h : A → ℕ) (m : ℕ) where
  slots : Finset ℕ
  label : ℕ → A
  fit : ∀ u ∈ slots, u + h (label u) ≤ m
  cover : ∀ v < m, ∃ u ∈ slots, ∃ a < h (label u), v = u + a
  unique : ∀ u ∈ slots, ∀ v ∈ slots, ∀ a < h (label u), ∀ b < h (label v),
    u+a = v+b → u = v

namespace Tiling
variable {A : Type*} {h : A → ℕ} {m : ℕ} (W : Tiling h m)

theorem sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ v ∈ range m, f v) =
      ∑ u ∈ W.slots, ∑ a ∈ range (h (W.label u)), f (u+a) := by
  rw [sum_sigma' W.slots (fun u ↦ range (h (W.label u))) (fun u a ↦ f (u+a))]
  symm
  apply sum_bij (fun b _ ↦ b.1+b.2)
  · intro b hb
    obtain ⟨hu,ha⟩ := mem_sigma.mp hb
    exact mem_range.mpr ((Nat.add_lt_add_left (mem_range.mp ha) _).trans_le (W.fit _ hu))
  · rintro ⟨u,a⟩ hu ⟨v,b⟩ hv he
    obtain ⟨hu,ha⟩ := mem_sigma.mp hu
    obtain ⟨hv,hb⟩ := mem_sigma.mp hv
    have he' : u = v := W.unique _ hu _ hv _ (mem_range.mp ha) _ (mem_range.mp hb) he
    change u+a=v+b at he
    obtain rfl := he'
    obtain rfl := Nat.add_left_cancel he
    rfl
  · intro v hv
    obtain ⟨u,hu,a,ha,rfl⟩ := W.cover v (mem_range.mp hv)
    exact ⟨⟨u,a⟩,mem_sigma.mpr ⟨hu,mem_range.mpr ha⟩,rfl⟩
  exact fun _ _ ↦ rfl

theorem heights : ∑ u ∈ W.slots, h (W.label u) = m := by
  simpa using (W.sum (fun _ ↦ (1:ℕ))).symm

def stack (hm : 0 < m) : Stack A where
  slots := W.slots
  label := W.label
  v := fun u ↦ u
  w := fun u ↦ h (W.label u) / (m:ℝ)
  nonneg := fun _ _ ↦ by positivity
  total := by
    rw [← sum_div, ← Nat.cast_sum,W.heights,div_self (by positivity)]

end Tiling
end PMix.Columns
