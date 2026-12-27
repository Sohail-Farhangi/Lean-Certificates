module

public import Szemeredi.MomentsSection

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}

/-! ## Measurability after integrating out the other coordinates

Project only the entire-face factors of a finite approximation. The section
criterion and freshness imply that this operation cannot increase the L² error.
This proves measurability for the join of the other coordinates and the recoverable
factor, with no assumption of a density for the full joint distribution. -/

variable {hx : MeasurePreserving x μ ν} {hm : m ≤ mx} {hY : Y ≤ mo}

/-- Every section against bounded tests of the other nodes is measurable
in the subfactor C of the face. -/
def Sections (hx : MeasurePreserving x μ ν) (a : H μ) : Prop :=
  ∀ b : H μ, AEStronglyMeasurable[Y] b μ → ∀ B : ℝ, ∀ hB : Bdd B b,
    AEStronglyMeasurable[C] (collapse hx (weight hB a)) ν

theorem sum_base {n : ℕ} {a : Fin n → H μ}
    (h : ∀ i, AEStronglyMeasurable[Y] (a i) μ) :
    AEStronglyMeasurable[Y] (∑ i, a i : H μ) μ :=
  mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ) |>.mp
    ((lpMeas ℝ ℝ Y 2 μ).sum_mem (fun i _ =>
      mem_lpMeas_iff_aestronglyMeasurable.mpr (h i)))

theorem Sections.sum {n : ℕ} {a : Fin n → H μ}
    (h : ∀ i, Sections (Y := Y) (C := C) hx (a i)) :
    Sections (Y := Y) (C := C) hx (∑ i, a i) := by
  intro b hb B hB
  rw [map_sum, map_sum]
  exact sum_base fun i => h i b hb B hB

theorem Sections.test {a : H μ} (h : Sections (Y := Y) (C := C) hx a)
    (hC : C ≤ mx) {b : H μ} (hb : AEStronglyMeasurable[Y] b μ)
    {B : ℝ} (hB : Bdd B b) (e : H ν) :
    ⟪a, weight hB (pull hx e)⟫ = ⟪a, weight hB (pull hx (Q hC e))⟫ := by
  rw [← inner_prod (weight_prod hB a) (weight_prod hB _),
    ← inner_prod (weight_prod hB a) (weight_prod hB _), ← inner_collapse hx,
    ← inner_collapse hx, ← innerQ, Q_fix hC (h b hb B hB)]

variable [IsProbabilityMeasure μ]

theorem sections_product (hf : Fresh hx hm hY) (hmC : m ≤ C) {b : H μ}
    (hb : AEStronglyMeasurable[Y] b μ) {B : ℝ} (hB : Bdd B b)
    {e : H ν} (he : AEStronglyMeasurable[C] e ν) :
    Sections (Y := Y) (C := C) hx (weight hB (pull hx e)) := by
  intro c hc D hD
  have hbc := weight_prod hD b
  have hp := prod_assoc hbc (weight_prod hB (pull hx e)) (weight_prod hD _)
  have hk := collapse_prod hx hp (prod_bdd hbc hD hB)
  exact prod_base hk ((collapse_base hx hf (prod_base hbc hc hb)).mono hmC) he

theorem section_projection (hf : Fresh hx hm hY) (hmC : m ≤ C)
    (hC : C ≤ mx) {a : H μ} (h : Sections (Y := Y) (C := C) hx a)
    {n : ℕ} {b : Fin n → H μ} {B : Fin n → ℝ} (hb : ∀ i, AEStronglyMeasurable[Y] (b i) μ)
    (hB : ∀ i, Bdd (B i) (b i)) (e : Fin n → H ν) :
    ‖a - ∑ i, weight (hB i) (pull hx (Q hC (e i)))‖ ≤
      ‖a - ∑ i, weight (hB i) (pull hx (e i))‖ := by
  let u := ∑ i, weight (hB i) (pull hx (e i))
  let v := ∑ i, weight (hB i) (pull hx (Q hC (e i)))
  have hv : Sections (Y := Y) (C := C) hx v :=
    Sections.sum fun i => sections_product hf hmC (hb i) (hB i) (Q_base hC (e i))
  have heq (t : H μ) (ht : Sections (Y := Y) (C := C) hx t) :
      ⟪t, u⟫ = ⟪t, v⟫ := by
    simp only [u, v, inner_sum]
    exact Finset.sum_congr rfl fun i _ => ht.test hC (hb i) (hB i) (e i)
  have he : ⟪a - v, a - u⟫ = ‖a - v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right, inner_sub_right (x := a - v) (y := a)
      (z := v), inner_sub_left a v u, inner_sub_left a v v, heq a h, heq v hv]
  have hi := real_inner_le_norm (a - v) (a - u)
  rw [he, sq] at hi
  by_cases h0 : ‖a - v‖ = 0
  · exact h0.le.trans (norm_nonneg _)
  exact le_of_mul_le_mul_left hi (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))


variable {S : Type*} {y : Ω → X}
  {R : S → X → X} {q : Ultrafilter S}

variable {hy : MeasurePreserving y μ ν}
  {hR : ∀ s, MeasurePreserving (R s) ν ν} {hL : L ≤ mo}
  {hK : K ≤ mo} (G : Graph hx hy hR q hY hL hK)


namespace Graph

theorem measurable_remaining [IsProbabilityMeasure ν] (hf : Fresh hx hm hY)
    {a : H μ} (ha : AEStronglyMeasurable[K] a μ) (hap : G.OutputApprox a) :
    AEStronglyMeasurable[Y ⊔ (factor hR q hm).comap x] a μ := by
  have hc : factor hR q hm ≤ mx := factor_le hR q hm
  have hjoin : Y ⊔ (factor hR q hm).comap x ≤ mo :=
    sup_le hY ((MeasurableSpace.comap_mono hc).trans hx.measurable.comap_le)
  have hs : Sections (Y := Y) (C := factor hR q hm) hx a :=
    fun _ hb _ hB => G.section_factor hf ha hap hb hB
  suffices a ∈ closure {v : H μ | AEStronglyMeasurable[Y ⊔ (factor hR q hm).comap x] v μ} by
    rwa [(isClosed_aestronglyMeasurable hjoin).closure_eq] at this
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, B, e, t, he, ht, _, herr⟩ := hap ε hε
  obtain ⟨s, hs'⟩ := ((G.limit_dist ha he ht).eventually (gt_mem_nhds herr)).exists
  refine ⟨∑ i, weight ((t i).oldBound s) (pull hx (Q hc (U (hR s) (e i)))), ?_, ?_⟩
  · exact sum_base fun i => prod_base (weight_prod _ _)
      ((G.other _ (ht i) s).mono le_sup_left)
      ((pull_sub hx (Q_base hc _)).mono le_sup_right)
  · rw [dist_eq_norm]
    exact (section_projection hf (base_le_factor hR q hm) hc hs
      (fun i => G.other _ (ht i) s) (fun i => (t i).oldBound s)
      (fun i => U (hR s) (e i))).trans_lt hs'

end Graph
end Szemeredi.Moments
