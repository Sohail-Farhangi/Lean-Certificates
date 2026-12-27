module
public import Szemeredi.Quantize

/-!
# The missing top face gives a sublinear code

A seed associated to a proper face omits some direction i. Group all
such seeds for a fixed i together. For an array with d+1 directions
the quantized seeds on the grid [n]^(d+1) take at most B n^d bits.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

abbrev Site (d : ℕ) := Fin (d+1) → ℕ

variable {d : ℕ} {Ω : Type*} [m₀ : MeasurableSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  (m : Fin (d+1) → MeasurableSpace Ω)
  (cg : ∀ j, @CountablyGenerated Ω (m j))
  (T : Site d → Ω → Ω)

/-- T s brings the data at s to the origin. Every event in the field
for direction i reads only the indices other than i. -/
def OmitsDirection : Prop :=
  ∀ (i : Fin (d+1)) (s t : Site d), s ∘ i.succAbove = t ∘ i.succAbove →
    ∀ A, MeasurableSet[m i] A → ∀ x, T s x ∈ A ↔ T t x ∈ A

omit m₀ in
private theorem codebook (hT : OmitsDirection m T) (b : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, ∃ c : Ω → Fin (2 ^ (B * n^d)),
      ∀ x y, c x = c y → ∀ s : Fin (d+1) → Fin n,
        T (fun i => (s i).val) y ∈ box m cg univ b (T (fun i => (s i).val) x) := by
  classical
  let P := fun i => @countablePartition Ω (m i) (cg i) b
  have hf : ∀ i, Fintype (P i) := fun i => (@finite_countablePartition Ω (m i) (cg i) b).fintype
  let C := ∀ i, P i
  let B := Fintype.card C
  refine ⟨B, fun n => ?_⟩
  let D := (Fin d → Fin n) → C
  have hD : Fintype.card D ≤ Fintype.card (Fin (2 ^ (B * n^d))) := by
    simp only [D, Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := B)).le _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hD
  let a := fun (u : Fin d → Fin n) (i : Fin (d+1)) =>
    i.insertNth (α := fun _ => ℕ) 0 (fun j => (u j).val)
  let f : Ω → D := fun x u i =>
    ⟨atom m cg b (T (a u i) x) i, @countablePartitionSet_mem Ω (m i) (cg i) b _⟩
  refine ⟨e ∘ f, fun x y hxy s => ?_⟩
  have he : f x = f y := e.injective hxy
  refine mem_iInter₂.mpr fun i _ => ?_
  let t := fun i => (s i).val
  let u := s ∘ i.succAbove
  have hu : t ∘ i.succAbove = a u i ∘ i.succAbove := by
    rw [show a u i ∘ i.succAbove = (fun j => (u j).val) from Fin.insertNth_comp_succAbove _ _ _]
    rfl
  let A := atom m cg b (T t x) i
  have hA : MeasurableSet[m i] A := level_le m cg b i _ (atom_meas m cg b (T t x) i)
  have hh := hT i t (a u i) hu A hA
  apply (hh y).mpr
  have ha : A ∈ P i := @countablePartitionSet_mem Ω (m i) (cg i) b (T t x)
  rw [← @countablePartitionSet_eq_iff Ω (m i) (cg i) b (T (a u i) y) A ha]
  change (f y u i).val = A
  rw [← he]
  exact (@countablePartitionSet_eq_iff Ω (m i) (cg i) b (T (a u i) x) A ha).mpr
    ((hh x).mp (@mem_countablePartitionSet Ω (m i) (cg i) b (T t x)))

private theorem grid (n : ℕ) :
    ∃ s : ℕ → Site d, InjOn s (Iio (n ^ (d+1))) ∧
      ∀ j < n ^ (d+1), ∃ t : Fin (d+1) → Fin n, s j = (fun i => (t i).val) := by
  let e : Fin (n ^ (d+1)) ≃ (Fin (d+1) → Fin n) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let s := fun (j : ℕ) (i : Fin (d+1)) =>
    if h : j < n ^ (d+1) then (e ⟨j,h⟩ i).val else 0
  refine ⟨s, ?_, fun j hj => ⟨e ⟨j,hj⟩, funext fun _ => dite_eq_left hj⟩⟩
  intro a ha b hb hab
  suffices he : e ⟨a,ha⟩ = e ⟨b,hb⟩ from congrArg Fin.val (e.injective he)
  funext i
  apply Fin.ext
  simpa only [s, dite_eq_left (show a < _ from ha), dite_eq_left (show b < _ from hb)] using congrFun hab i

include cg in
/-- A binary label built from a hierarchy without the top seed has
vanishing coding rate. No independence assumption is required. -/
theorem compressible_of_omits (hm : ∀ i, m i ≤ m₀)
    (hT : OmitsDirection m T) (hp : ∀ s, MeasurePreserving (T s) μ μ)
    (X : Ω → Bool) (hX : Measurable[localField m univ] X) :
    Compressible μ (fun s x => X (T s x)) := by
  classical
  intro ε hε
  obtain ⟨b, Y, hY, herror, hbox⟩ := quantize μ m cg hm X hX hε
  obtain ⟨B, hB⟩ := codebook m cg T hT b
  obtain ⟨n, hn⟩ := exists_nat_gt ((B : ℝ) / ε)
  have hn' : (B : ℝ) < ε * n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hn
  have hn0 : 0 < (n : ℝ) := pos_of_mul_pos_right
    ((Nat.cast_nonneg B).trans_lt hn') hε.le
  obtain ⟨c, hc⟩ := hB n
  obtain ⟨s, hs, ht⟩ := grid (d := d) n
  have ne := nonempty_of_isProbabilityMeasure μ
  let E := fun i j => Y (T (s j) (Function.invFun c i))
  have he : ∀ j < n ^ (d+1), ∀ x, E (c x) j = Y (T (s j) x) := by
    intro j hj x
    obtain ⟨t, hst⟩ := ht j hj
    have hcx : c x = c (Function.invFun c (c x)) := (Function.invFun_eq ⟨x, rfl⟩).symm
    unfold E
    rw [hst]
    exact hbox _ _ (hc x _ hcx t)
  refine ⟨n ^ (d+1), B * n^d, s, E, c, hs, ?_, ?_, ?_⟩
  · push_cast
    rw [pow_succ, mul_comm ((n : ℝ)^d), ← mul_assoc]
    exact mul_lt_mul_of_pos_right hn' (by positivity)
  · intro j hj
    simp_rw [he j hj]
    exact hY.comp (hp (s j)).measurable
  · intro j hj
    simp_rw [he j hj]
    let D := {x | Y x ≠ X x}
    have hD : MeasurableSet D :=
      measurable_mismatch hY (hX.mono (localField_le m hm _) le_rfl)
    exact ((hp (s j)).measureReal_preimage hD.nullMeasurableSet).trans_le herror

include cg in
/-- Origin recovery for an observation of proper faces of a transitive array. -/
theorem recover_seeded (hm : ∀ i, m i ≤ m₀)
    (hT : OmitsDirection m T) (hp : ∀ s, MeasurePreserving (T s) μ μ)
    (X : Ω → Bool) (hX : Measurable[localField m univ] X)
    (he : TransitiveSites μ (fun s x => X (T s x)) 0) :
    ∃ A, MeasurableSet[punctured (fun s x => X (T s x)) 0] A ∧
      ∀ᵐ x ∂μ, x ∈ A ↔ X (T 0 x) = true :=
  recover_origin μ _ _ (fun s => (hX.mono (localField_le m hm _) le_rfl).comp (hp s).measurable)
    he (compressible_of_omits μ m cg T hm hT hp X hX)

end Szemeredi.Seeds
