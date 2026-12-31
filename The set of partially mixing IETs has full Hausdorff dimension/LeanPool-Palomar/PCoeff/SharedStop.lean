module

public import PCoeff.AgreeTo

/-! # Finding a common stop without monotonicity of roof sums -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Charts
open Site
variable (A : Charts G d) {D : ι → Site α} {l m : List ι} {n : ℕ}

variable {A} {W B : ℝ} (Z : Gap A D W B) {x y : Choices D} {j N : ℕ}


include Z in
theorem shared_stop (hN : N ≤ l.length)
    (hs : (n:ℝ)/2 ≤ N*G.z) (hW : 0 ≤ W) (ht : W < (n:ℝ)/2)
    (hc : dist (A.width l x) (A.width l y) ≤ bsize n) :
    ∃ k : Fin N, x ∈ hit G D (l.take (k.val+1)) n W B ∧
      run D x (l.take (k.val+1)) = run D y (l.take (k.val+1)) := by
  let q := fun i : ℕ ↦ G.roof _ (run D x (l.take i))
  have hu : N ≤ depth D (l.take N) := by
    simpa only [List.length_take_of_le hN] using steps D (l.take N)
  have he : ∃ i, (n:ℝ)/2-W ≤ q i := by
    refine ⟨N,le_trans ?_ (G.large _ _)⟩
    exact (sub_le_self _ hW).trans (hs.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hu) G.zpos.le))
  have h₀ : q 0 = 0 := G.unit (run D x [])
  have hN' : Nat.find he ≤ N := by
    apply Nat.find_min' he
    refine le_trans ?_ (G.large _ _)
    exact (sub_le_self _ hW).trans (hs.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hu) G.zpos.le))
  have ha := Nat.find_spec he
  have hb : ∀ i < Nat.find he, q i ≤ (n:ℝ)/2-W :=
    fun _ hi ↦ (lt_of_not_ge (Nat.find_min he hi)).le
  cases hj : Nat.find he with
  | zero =>
    rw [hj,h₀] at ha
    linarith
  | succ j =>
    rw [hj] at ha hb hN'
    have hjl := hN'.trans hN
    refine ⟨⟨j,hN'⟩,?_,agree_to Z hjl hb hc⟩
    change (n:ℝ)/2-W ≤ q (j+1) ∧ q (j+1) ≤ (n:ℝ)/2+B
    exact ⟨ha,(reach_bound Z x hjl).trans (add_le_add
      ((hb j (by omega)).trans (sub_le_self _ hW)) le_rfl)⟩

end Charts

end Radial

end PMix.Fixed
