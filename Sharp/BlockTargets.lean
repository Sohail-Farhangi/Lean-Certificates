module

public import Sharp.Statements
public import Sharp.Bridges

/-! # Certificate targets for the block bounds and CRT transfer -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

namespace Certified

/-- Proposition 2.2: tensor bound for the maximum over actual times.
The set D need only contain the edge differences of the chosen layout. -/
theorem proposition_2_2_power {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (hT : MeasurePreserving T μ μ)
    (A : Set X) (hA : MeasurableSet A)
    (b : Paper.GoodBlock) (φ : Paper.V b.n → ℕ) (D : Finset ℕ) (hD : D.Nonempty)
    (he : ∀ x y, Paper.distance x y = b.d → Nat.dist (φ x) (φ y) ∈ D) (k : ℕ) :
    2 ^ (1-b.p) * μ.real A ^ ((k:ℝ)*b.p) - b.ε ≤ Paper.peak μ T A D hD ^ k := by
  exact block_power hT hA b.toBlock φ D hD
    (fun x y e => he x y ((distH_eq x y).symm.trans e)) k

/-- Proposition 2.2: removal of the multiplicative loss in the limit. -/
theorem proposition_2_2_liminf {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (hT : MeasurePreserving T μ μ)
    (A : Set X) (hA : MeasurableSet A)
    (b : ℕ → Paper.GoodBlock) (s : ℝ) (hs : 0 < s)
    (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (he : Tendsto (fun j => (b j).ε) atTop (𝓝 0))
    (φ : ∀ j, Paper.V (b j).n → ℕ) (D : ℕ → Finset ℕ) (hD : ∀ j, (D j).Nonempty)
    (hg : ∀ j x y, Paper.distance x y = (b j).d → Nat.dist (φ j x) (φ j y) ∈ D j) :
    μ.real A ^ s ≤ liminf (fun j => Paper.peak μ T A (D j) (hD j)) atTop := by
  exact block_liminf hT hA hs (fun j => (b j).toBlock) hp he φ D hD
    (fun j x y e => hg j x y ((distH_eq x y).symm.trans e))

/-- The observation in Section 2: arbitrary positive dilations work for recurrence. -/
theorem arbitrary_scales (b : ℕ → Paper.GoodBlock) (s : ℝ)
    (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (hn : Tendsto (fun j => (b j).n) atTop atTop)
    (he : Tendsto (fun j => (b j).ε) atTop (𝓝 0))
    (m : ∀ j, Paper.Primes (b j).n) (H : ℕ → ℕ) (hH : ∀ j, 0 < H j) :
    Paper.nicely {r | ∃ j, ∃ w ∈ Paper.D (m j) (b j).d, r = H j * w} s := by
  exact nice_iff_image.mp (nice_arbitrary_scales (b := fun j => (b j).toBlock)
    hp hn he (fun j => (m j).toModuli) H hH)

/-- Section 2 and Remark B.2, including the exact support and cosine error. -/
theorem remark_B_2 (n d : ℕ) (hd : 0 < d) (hdn : d ≤ n) (m : Paper.Primes n) :
    (Paper.D m d).Nonempty ∧ (∀ r ∈ Paper.D m d, Paper.modulus m - r ∈ Paper.D m d) ∧
    ∃ φ : Paper.V n → ℕ, Function.Injective φ ∧ (∀ x, φ x < Paper.modulus m) ∧
      (∀ x i, φ x ≡ (x i).val [MOD m.q i]) ∧
      (∀ x y, Paper.distance x y = d → Nat.dist (φ x) (φ y) ∈ Paper.D m d) ∧
      ∀ x y i, let r : ℤ := (φ x:ℤ) - φ y
               let t : ℝ := ((m.q i:ℝ)-1)/(2*m.q i)
               (r ≡ 0 [ZMOD m.q i] ↔ x i = y i) ∧
               (r ≡ 0 [ZMOD m.q i] ∨ r ≡ 1 [ZMOD m.q i] ∨ r ≡ -1 [ZMOD m.q i]) ∧
               Real.cos (2*π*r*t) = (if x i = y i then 1 else -Real.cos (π/m.q i)) ∧
               |Real.cos (2*π*r*t) - (-1:ℝ)^((x i).val + (y i).val)| ≤
                 π^2/(2*(m.q i:ℝ)^2) := by
  let M := m.toModuli
  exact ⟨M.D_nonempty hd hdn,fun _ e => M.D_wrap e,M.φ,M.φ_inj,M.φ_lt,M.φ_mod,
    fun x y h => M.edge hd ((distH_eq x y).trans h),fun x y i =>
      ⟨M.diff_zero x y i, M.diff_res x y i, M.coord_formula x y i, M.coord_error x y i⟩⟩

end Certified

end Sharp
