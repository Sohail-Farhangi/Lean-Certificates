module

public import PCoeff.LocalRatio

/-! # Projective forgetting along arbitrary positive words -/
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

open PMix.SectionMap

theorem collapse (q : Active P A δ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (i : ι) (w : List ι),
      ∀ x ∈ simplex k, ∀ y ∈ simplex k,
      dist (ray (multiply A (i::w)) x) (ray (multiply A (i::w)) y) ≤
        c^w.length * (δ⁻¹ * δ⁻¹) := by
  obtain ⟨b,hb,hl,ha⟩ := ratio q
  have hc := sub_pos.mpr hl
  have hd := q.rich.pos
  have hm := q.rich.adm
  have hr (w) := Admissible.words hm w
  refine ⟨1-b,hc,by linarith,?_⟩
  intro i w x hx y hy
  refine Close.dist ?_ (by positivity) ((hr _).ray_mem hx) ((hr _).ray_mem hy)
  induction w using List.reverseRecOn with
  | nil =>
    simp only [multiply,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,List.length_nil,pow_zero,one_mul]
    exact close_of_floor ((hm i).ray_mem hx) ((hm i).ray_mem hy) hd
      ((hm i).ray_floor hx (q.reset _ _ hx.1)) ((hm i).ray_floor hy (q.reset _ _ hy.1))
  | append_singleton w a ih =>
    have he : multiply A (i::(w++[a])) = multiply A (i::w) * A a := by
      rw [← List.cons_append,multiply_append]
      simp [multiply]
    rw [he,(hr _).ray_mul hx,(hr _).ray_mul hy,List.length_append,List.length_singleton,
      pow_succ' (1-b),mul_assoc]
    have ht := (hr (i::w)).ray_mem hy
    exact ih.project (by positivity) hb.le hl.le ((hr _).ray_mem hx) ht
      (fun j t ↦ (hm a).nonneg t j) (fun j ↦ zero_lt_one.trans_le ((hm a).grows j))
      (overlap_of_row ht (ha a))

end PMix.Fixed.LocalTest
