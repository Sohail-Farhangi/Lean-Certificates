module

public import IET.ExtractionMeasurableFraction

/-! # Countable gluing for measurable rational functions -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Coefficient

variable {X G K : Type*} [MeasurableSpace X] [AddCommGroup G] [Field K]
  {P Q : X → Laurent G}

/-- Even overlapping measurable sets are permitted if all prescribed
sections have the required value on their respective sets. -/
def Regular.Glues (J : Regular X K) : Prop :=
  ∀ {f : X → K} (g : ℕ → X → K), (∀ i, J.reg (g i)) → ∀ (t : ℕ → Set X),
    (∀ i, MeasurableSet (t i)) → (∀ x, ∃ i, x ∈ t i) →
    (∀ i x, x ∈ t i → f x = g i x) → J.reg f

variable [Countable G] [Algebra (Laurent G) K] [IsFractionRing (Laurent G) K]

theorem rational_glues : (rational X G K).Glues := by
  classical
  intro f g hg t ht hh he
  change ∀ i, FractionFamily G (g i) at hg
  unfold FractionFamily at hg
  choose a b ha hb h using hg
  let k (x : X) := Nat.find (hh x)
  have hk (n) : MeasurableSet {x | k x = n} := by
    have hv : {x | k x = n} = t n ∩ ⋂ i : ℕ, ⋂ (_ : i < n), (t i)ᶜ := by
      ext x
      simp only [k,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,
        Nat.find_eq_iff]
    rw [hv]
    exact (ht n).inter (MeasurableSet.iInter (fun i => MeasurableSet.iInter
      (fun _ => (ht i).compl)))
  have glue (p : ℕ → X → Laurent G) (hp : ∀ i, PolynomialFamily (p i)) :
      PolynomialFamily (fun x => p (k x) x) := by
    intro v E hE
    have hv : (fun x => (p (k x) x).coeff v) ⁻¹' E =
        ⋃ i, {x | k x = i} ∩ (fun x => (p i x).coeff v) ⁻¹' E := by
      ext x
      simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
      exact ⟨fun hx => ⟨k x,rfl,hx⟩,by rintro ⟨i,rfl,hx⟩; exact hx⟩
    rw [hv]
    exact MeasurableSet.iUnion (fun i => (hk i).inter (hp i v hE))
  refine ⟨_,_,glue a ha,glue b hb,fun x => ?_⟩
  rw [he (k x) x (Nat.find_spec (hh x))]
  exact h (k x) x

end IET.Extraction
end
