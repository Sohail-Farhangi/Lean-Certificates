module
public import Katznelson.Mixtures

/-! A counting lemma for the independence-ratio side of the diagrams. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Function MeasureTheory
open scoped ENNReal

def Thin {B : Type} [Fintype B] (G : B → B → Prop) (η : ℝ≥0∞) : Prop :=
  ∀ s : Finset B, (∀ u ∈ s, ∀ v ∈ s, ¬ G u v) →
    (s.card : ℝ≥0∞) ≤ Fintype.card B * η

variable {m : ℕ} {B : Fin m → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]

abbrev Tuple (B : Fin m → Type) := ∀ i, B i

def swap (i : Fin m) (p : Tuple B × B i) : Tuple B × B i :=
  (update p.1 i p.2,p.1 i)

omit [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] in
theorem twice (i : Fin m) : Involutive (swap (B := B) i) := by
  rintro ⟨y,u⟩
  simp [swap]

omit [∀ i, Nonempty (B i)] in
theorem swap_sum (i : Fin m) (w : Tuple B → ℝ≥0∞) :
    (Fintype.card (B i) : ℝ≥0∞) * ∑ y, w y =
      ∑ y : Tuple B, ∑ u : B i, w (update y i u) := by
  have h := Fintype.sum_equiv (Involutive.toPerm _ (twice (B := B) i))
    (fun z => w (update z.1 i z.2)) (fun z => w z.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  dsimp only at h
  rw [h,Finset.sum_comm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem thin_count {i : Fin m} {G : B i → B i → Prop} {η : ℝ≥0∞}
    (h : Thin G η) (P : Tuple B → Prop) [DecidablePred P]
    (hi : ∀ y : Tuple B, ∀ u v, G u v → P (update y i u) → ¬ P (update y i v)) :
    (∑ y : Tuple B, if P y then (1:ℝ≥0∞) else 0) ≤ Fintype.card (Tuple B) * η := by
  apply (ENNReal.mul_le_mul_iff_right (a := (Fintype.card (B i) : ℝ≥0∞))
    (by exact_mod_cast (Fintype.card_pos (α := B i)).ne') (by finiteness)).mp
  rw [swap_sum,mul_left_comm]
  have he : (Fintype.card (Tuple B) : ℝ≥0∞) * (Fintype.card (B i) * η) =
      ∑ _ : Tuple B, Fintype.card (B i) * η := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [he]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_boole]
  apply h
  intro u hu v hv he'
  exact hi y u v he' (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2

def sample {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace X] (p : A → X) :
    ProbabilityMeasure X :=
  mix Finset.univ Finset.univ_nonempty (fun i => point (p i))

theorem thin_sample {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    {i : Fin m} {G : B i → B i → Prop} {η : ℝ≥0∞} (h : Thin G η)
    (p : Tuple B → X) (U : Set X)
    (hi : ∀ y : Tuple B, ∀ u v, G u v → p (update y i u) ∈ U → p (update y i v) ∉ U) :
    (sample p : Measure X) U ≤ η := by
  classical
  rw [sample,mix_apply,Finset.card_univ]
  simp only [point_apply,Set.indicator,Pi.one_apply]
  have hcard : (Fintype.card (Tuple B) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Tuple B)).ne'
  apply (mul_le_mul_right (thin_count h (fun y => p y ∈ U) hi) _).trans
  rw [← mul_assoc,ENNReal.inv_mul_cancel hcard (by finiteness),one_mul]

end Katznelson
end
