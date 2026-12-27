module
public import Szemeredi.ArraySites

/-!
# Local sampling, conditional independence statement

The joint field missing direction i may include arbitrary auxiliary
observations. It need only be insensitive to moving the i-th index.
The proof bounds the same correlation on grids of every side length.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {Ω J : Type*} [Fintype J]

def rectangles (R : J → MeasurableSpace Ω) : Set (Set Ω) :=
  {D | ∃ B : J → Set Ω, (∀ i, MeasurableSet[R i] (B i)) ∧ D = ⋂ i, B i}

omit [Fintype J] in
theorem rectangles_pi (R : J → MeasurableSpace Ω) : IsPiSystem (rectangles R) := by
  rintro _ ⟨B,hB,rfl⟩ _ ⟨C,hC,rfl⟩ _
  refine ⟨fun i => B i ∩ C i, fun i => (hB i).inter (hC i), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iInter, forall_and]

theorem rectangles_gen (R : J → MeasurableSpace Ω) :
    (⨆ i, R i) = generateFrom (rectangles R) := by
  classical
  refine le_antisymm (iSup_le fun i B hB => ?_) (generateFrom_le ?_)
  · refine measurableSet_generateFrom ⟨fun j => if i = j then B else univ, ?_, ?_⟩
    · intro j
      by_cases h : i = j
      · subst j; simpa
      · simp [h]
    · ext x
      simp only [mem_iInter]
      exact ⟨fun hx j => by split <;> simp [hx], fun h => by simpa using h i⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact MeasurableSet.iInter fun i => (le_iSup R i) _ (hB i)

theorem prod_bit_eq (B : J → Set Ω) (x : Ω) :
    (∏ i, bit (B i) x) = bit (⋂ i, B i) x := by
  by_cases h : x ∈ ⋂ i, B i
  · rw [bit, Set.indicator_of_mem h]
    exact Finset.prod_eq_one fun i _ => Set.indicator_of_mem (mem_iInter.mp h i) _
  rw [show bit (⋂ i, B i) x = 0 from Set.indicator_of_notMem h _]
  obtain ⟨i, hi⟩ := not_forall.mp (mt mem_iInter.mpr h)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

variable [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℕ} (H : Replicated μ d) (R : Fin d → MeasurableSpace Ω)

/-- The field at a node missing index i does not see the i-th permutation. -/
def OmitsField : Prop :=
  ∀ i (x y : Fin d → ℕ), (∀ j, j ≠ i → x j = y j) → ∀ B, MeasurableSet[R i] B →
    H.T x ⁻¹' B = H.T y ⁻¹' B

theorem local_bound (hR : ∀ i, R i ≤ m₀) (ho : OmitsField H R)
    {A : Set Ω} (hA : MeasurableSet[H.node] A) (B : Fin d → Set Ω)
    (hB : ∀ i, MeasurableSet[R i] (B i)) (n : ℕ) [NeZero n] :
    (∫ x in ⋂ i, B i, residual μ H.parent A x ∂μ) ^ (2^d) ≤ (d : ℝ) / n := by
  let s := fun (x : Fin d → Fin n) (i : Fin d) => (x i).val
  let a := fun x => H.innovation A (s x)
  let b := fun i x => bit (H.T (s x) ⁻¹' B i)
  have ha : ∀ x, UnitTest μ (a x) := fun x => H.innovation_test hA _
  have hb : ∀ i x, UnitTest μ (b i x) := fun i x =>
    UnitTest.bit_test ((H.mp _).measurable (hR i _ (hB i)))
  apply le_trans (b := (d : ℝ) / Fintype.card (Fin n)) _ (by simp)
  refine integrated_cube_bound a b ha hb ?_ ?_ ?_
  · intro i x y h
    exact congrArg bit (ho i (s x) (s y) (fun j hj => congrArg Fin.val (h j hj)) _ (hB i))
  · intro x y hx
    have he : Function.Injective s := fun u v h => funext fun i => Fin.ext (congrFun h i)
    exact H.innovation_moment hA (fun _ => false) (he.comp (selectVertex_injective hx))
  · intro x
    let D := ⋂ i, B i
    have hD : MeasurableSet D := MeasurableSet.iInter fun i => hR i _ (hB i)
    have hf : Measurable (residual μ H.parent A) :=
      measurable_residual (H.parent_le.trans H.node_le) (H.node_le _ hA)
    rw [← mp_setIntegral (H.mp (s x)) hf hD, ← integral_indicator ((H.mp (s x)).measurable hD)]
    apply integral_congr_ae
    filter_upwards [mp_residual (H.mp (s x)) (H.parent_le.trans H.node_le)
      (H.node_le _ hA)] with w hw
    change a x w = residual μ H.parent A (H.T (s x) w) at hw
    rw [hw]
    unfold b
    rw [prod_bit_eq, ← preimage_iInter]
    change (fun w => residual μ H.parent A (H.T (s x) w) * bit (H.T (s x) ⁻¹' D) w) w =
      (H.T (s x) ⁻¹' D).indicator (fun w => residual μ H.parent A (H.T (s x) w)) w
    exact congrFun (mul_bit (H.T (s x) ⁻¹' D) (fun w => residual μ H.parent A (H.T (s x) w))) w


/-- Local sampling for nonempty types. The projection of a distinguished
node onto the lower joint fields is exactly its strict-parent projection. -/
theorem local_sampling (hd : d ≠ 0) (hR : ∀ i, R i ≤ m₀) (ho : OmitsField H R)
    (hp : H.parent ≤ ⨆ i, R i) : RelativeTo μ H.node (⨆ i, R i) H.parent := by
  have hr : (⨆ i, R i) ≤ m₀ := iSup_le hR
  refine relative_of_centered H.node_le hr hp fun A hA => ?_
  have ha := H.node_le _ hA
  have hp' := H.parent_le.trans H.node_le
  refine extend_zero hr (rectangles_gen R) (rectangles_pi R)
    (integrable_residual ha) (integral_residual_zero hp' ha) ?_
  rintro _ ⟨B,hB,rfl⟩
  let t := ∫ x in ⋂ i, B i, residual μ H.parent A x ∂μ
  change t = 0
  by_contra h
  have ht : 0 < t ^ (2^d) := by
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hd
    rw [he, pow_succ', pow_mul]
    exact pow_pos (sq_pos_of_ne_zero h) _
  obtain ⟨n, hn⟩ := exists_nat_gt ((d : ℝ) / t ^ (2^d))
  have hpos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have ne : NeZero n := ⟨Nat.ne_of_gt (by exact_mod_cast hpos)⟩
  have hu : (d : ℝ) / n < t ^ (2^d) := by
    rw [div_lt_iff₀ hpos, mul_comm]
    exact (div_lt_iff₀ ht).mp hn
  exact hu.not_ge (local_bound H R hR ho hA B hB n)

end Szemeredi.Seeds
