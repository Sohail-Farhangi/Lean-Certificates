module

public import PCoeff.LocalAdjust
public import PCoeff.LocalLag

/-! # Exponential forgetting at the scale of the next window -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed.LocalTest

open PMix.Tree PMix.Window Real Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Dictionary ι}
  {E F : ℕ → List ι → Prop}

open Matrix PMix.Wedge
open scoped Matrix
variable {k : ℕ} {A : ι → Square k} {δ : ℝ} {x y : Row k}

theorem forget (q : Active P A δ) (T : Settings A) :
    ∃ r : ℕ, ∀ᶠ n : ℕ in atTop, ∀ u : List ι, u.length = r*n →
      ∀ x y : Row k, (∀ i, 0 ≤ x i) → 0 < total x → (∀ i, 0 ≤ y i) → 0 < total y →
        T.B^n * dist (hat (x ᵥ* multiply A u)) (hat (y ᵥ* multiply A u)) ≤ T.η/2 := by
  obtain ⟨c,hc,hl,hm⟩ := collapse q
  have hb := one_le_two.trans T.two
  have hd := q.rich.pos
  obtain ⟨r,hp,hr⟩ := lag hb hc hl (half_pos T.rad) (K := δ⁻¹ * δ⁻¹) (by positivity)
  refine ⟨r,?_⟩
  filter_upwards [hr,eventually_gt_atTop 0] with n hn hn' u hu x y hx tx hy ty
  have hx₀ := Nat.mul_pos hp hn'
  cases u with
  | nil => simp only [List.length_nil] at hu; omega
  | cons i u =>
    rw [← prop _ tx,← prop _ ty]
    have hb' := zero_lt_one.trans_le hb
    have hu' := hm i u _ (simple hx tx) _ (simple hy ty)
    exact (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ T.B^n)).trans (hn _ hu)

end PMix.Fixed.LocalTest
