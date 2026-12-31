module

public import PCoeff.Sheet
public import PCoeff.BoxCover

/-! # Adding the costs of countably many projected cylinders -/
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


variable {α : Type} [Countable α] {p L B : ℝ}
variable {r₀ : α → ℝ} {S : α → Set (Space d)}

omit [Countable α] in
theorem cover_sum {E : α → Finset (Space d)}
    (hw : Summable (fun i ↦ exp (-p*r₀ i))) (hb : (∑' i, exp (-p*r₀ i)) ≤ B)
    (hL : 0 ≤ L)
    (he : ∀ i, sumCost t (E i) (scale (r₀ i)) ≤ ENNReal.ofReal (L * exp (-p*r₀ i))) :
    (∑' a : (i : α) × ↥(E i), ediam (closedBall a.2.val (2 * scale (r₀ a.1))) ^ t)
      ≤ ENNReal.ofReal (L * B) := by
  rw [ENNReal.tsum_sigma (fun i (x : ↥(E i)) ↦ ediam (closedBall x.val (2 * scale (r₀ i))) ^ t)]
  simp_rw [tsum_fintype]
  refine (ENNReal.tsum_le_tsum he).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg hL (exp_pos _).le) (hw.mul_left L),
    tsum_mul_left]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb hL)

theorem assemble (hd : 1 ≤ d) (hH : 1 ≤ H) (hC : 0 < C)
    (hp : 0 ≤ Section.rhs (k:=d) p)
    (Q : ∀ i, Box (S i) H C (r₀ i))
    (hw : Summable (fun i ↦ exp (-p*r₀ i))) (hb : (∑' i, exp (-p*r₀ i)) ≤ B)
    (hr : ∀ i, r ≤ r₀ i) (hs : s ⊆ ⋃ i, S i) :
    Nonempty (Sheet s (Section.rhs (k:=d) p) (budget d H C p*B) (4 * scale r)) := by
  choose E hE he using fun i ↦ (Q i).cover hd hH hC hp
  refine ⟨⟨(i : α) × ↥(E i),fun a ↦ closedBall a.2.val (2 * scale (r₀ a.1)),?_,?_,
    cover_sum hw hb (budget_nn d hH hC p) he⟩⟩
  · intro a
    refine (ball_diam _ _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
      (by norm_num)))
    exact exp_le_exp.mpr (by linarith [hr a.1])
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hE i hi)
  exact mem_iUnion.mpr ⟨⟨i,a⟩,ha⟩

end Upper

end Radial

end PMix.Fixed
