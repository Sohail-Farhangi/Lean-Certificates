module
public import Covers.Integer

/-! The common lag uses shrinking tolerances; the vertex offsets may use one fixed tolerance. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom

variable {S : Loom} {Y : Type} [PseudoMetricSpace Y] {f : S.Space → Y}
  {ε : ℝ} {i : ℤ} {E : S.Engine}

theorem Loom.ray_inv (S : Loom) (n : ℕ) (v : Deck) :
    S.ray n (-v) = (S.ray n v)⁻¹ := by
  have h := S.ray_pow n v 0
  rw [zero_smul,pow_zero] at h
  apply eq_inv_of_mul_eq_one_left
  rw [← S.ray_add,neg_add_cancel,h]

theorem Near.sign_it {n : ℕ} {v : Deck} (a : Near E f ε i (S.ray n v)) (b : Bool) :
    Near E f ε (sign b i) (S.ray n (sign b v)) := by
  cases b
  · exact a
  simp only [sign,ite_true,Loom.ray_inv]
  exact a.neg

theorem Near.obtain_nat (E : S.Engine) (hf : Continuous f) (he : 0 < ε)
    (n : ℕ) (v : Deck) :
    ∃ i : ℕ, Near E f ε i (S.ray n v) := by
  obtain ⟨k,hk⟩ := E.pick hf (S.ray_mem n v) he
  refine ⟨11*k,⟨by exact_mod_cast dvd_mul_right 11 k,S.ray_mem _ _,?_⟩⟩
  rw [zpow_natCast]
  exact hk

theorem Near.enlarge {n m : ℕ} (hn : n ≤ m) {v : Deck} (hv : FiniteAt n v)
    (a : Near E f ε i (S.ray n v)) : Near E f ε i (S.ray m v) := by
  have hm : FiniteAt m v := fun t ht => hv t (hn.trans ht)
  rwa [S.ray_eq hm,S.same hm hv rfl,← S.ray_eq hv]

variable {r : Specs} {P₀ : Set Profile} {P : Plan P₀} {A : Factory r}

structure Program (P : Plan P₀) (A : Factory r) where
  low : ℕ → Deck
  bound : ∀ i, FiniteAt (i+1) (low i)
  place : ∀ n i, (A (start n+i)).C.X → LabelAt P A n i → Deck

end Katznelson.Eleven
end
