module

public import Sharp.ReturnBlocks
public import Mathlib.Data.Nat.Dist

/-! # The orbit calculation, Proposition 2.2 and Section 5 -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter Topology

namespace Sharp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X} {A : Set X}

def autocorr (μ : Measure X) (T : X → X) (A : Set X) (r : ℕ) := corr μ A (T^[r])

omit [IsProbabilityMeasure μ] in
theorem orbit_gap (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (m n : ℕ) :
    autocorr μ T A (Nat.dist m n) = μ.real (T^[m] ⁻¹' A ∩ T^[n] ⁻¹' A) := by
  have h (m n : ℕ) (hmn : m ≤ n) :
      autocorr μ T A (Nat.dist m n) = μ.real (T^[m] ⁻¹' A ∩ T^[n] ⁻¹' A) := by
    rw [Nat.dist_eq_sub_of_le hmn, autocorr, corr,
      ← (hT.iterate m).measureReal_preimage
        (hA.inter ((hT.iterate (n-m)).measurable hA)).nullMeasurableSet,
      Set.preimage_inter, ← Set.preimage_comp, ← Function.iterate_add, Nat.sub_add_cancel hmn]
  rcases le_total m n with hm|hm
  · exact h _ _ hm
  · rw [Nat.dist_comm, Set.inter_comm]; exact h _ _ hm

/-- The actual finite maximum over a block of times, not the average over cube edges. -/
def maxReturn (μ : Measure X) (T : X → X) (A : Set X) (D : Finset ℕ) (h : D.Nonempty) :=
  D.sup' h (autocorr μ T A)

theorem block_power (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (b : Block) (φ : Cube b.n → ℕ) (D : Finset ℕ) (hD : D.Nonempty)
    (he : ∀ x y, distH x y = b.d → Nat.dist (φ x) (φ y) ∈ D) (k : ℕ) :
    2 ^ (1-b.p) * μ.real A ^ ((k:ℝ)*b.p) - b.err ≤ maxReturn μ T A D hD ^ k := by
  apply b.tensor (U := fun x => T^[φ x] ⁻¹' A) (μ := μ)
  · exact fun x => (hT.iterate _).measurable hA
  · exact fun x => (hT.iterate _).measureReal_preimage hA.nullMeasurableSet
  · intro x y hxy
    rw [← orbit_gap hT hA]
    exact le_sup' (autocorr μ T A) (he x y hxy)

/-- The liminf estimate needs no separation assumption on scales. -/
theorem block_liminf (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    {s : ℝ} (hs : 0 < s) (b : ℕ → Block)
    (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (he : Tendsto (fun j => (b j).err) atTop (𝓝 0))
    (φ : ∀ j, Cube (b j).n → ℕ) (D : ℕ → Finset ℕ) (hD : ∀ j, (D j).Nonempty)
    (hg : ∀ j x y, distH x y = (b j).d → Nat.dist (φ j x) (φ j y) ∈ D j) :
    μ.real A ^ s ≤ liminf (fun j => maxReturn μ T A (D j) (hD j)) atTop := by
  refine tensor_liminf measureReal_nonneg hs hp he ?_ ?_
    (fun j => block_power hT hA (b j) (φ j) (D j) (hD j) (hg j))
  · intro j
    obtain ⟨r,hr⟩ := hD j
    exact le_sup'_of_le _ hr measureReal_nonneg
  · intro j
    exact sup'_le _ _ fun r _ => prob_le_one _

theorem nice_of_layout {s : ℝ} (hs : 2 < s) {R : Set ℕ}
    (φ : ∀ i, Cube (blockAt i).n → ℕ)
    (h : ∀ i, s < tag i → ∀ x y, distH x y = (blockAt i).d →
      Nat.dist (φ i x) (φ i y) ∈ R ∧ i ≤ Nat.dist (φ i x) (φ i y)) :
    Nice R s := by
  intro X m st μ pm T hT A hA ha
  apply returns_blocks hs ha (μ := μ) (fun i x => (T : X → X)^[φ i x] ⁻¹' A)
    (fun i x => (hT.iterate _).measurable hA)
    (fun i x => (hT.iterate _).measureReal_preimage hA.nullMeasurableSet)
  intro F hf
  obtain ⟨N,hN⟩ := hf.bddAbove
  filter_upwards [eventually_gt_atTop N] with i hi hi' x y hxy
  have e := h i hi' x y hxy
  exact ⟨_, e.1, fun hmem => (hi.trans_le e.2).not_ge (hN hmem), orbit_gap hT hA _ _⟩

end Sharp
