module
public import Szemeredi.ArrayCode
public import Szemeredi.ArrayPrior
public import Szemeredi.ArrayDirections

/-!
# Local sampling on a distinguished diagram

The types can be any downward closed family enumerated with parents first.
The exposed variables are sampled before the joint residual information.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Array

variable {d n : ℕ} {B : Set ℕ} {x : Cell d} {Ω : Type*} {A F : Bits d Ω}
  {D : Fin n → Finset (Fin d)} [m₀ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem encoded_hierarchy (hB : B.Infinite) (hx : ∀ i, x i ∉ B) (hD : Schedule D)
    (hF : ∀ a, MeasurableSet (F a)) (he : Exchangeable μ F) (i : Fin n) :
    RelativeTo μ (Diagram.fields (encode F B x D) i)
      (prior (Diagram.fields (encode F B x D)) i.val)
      (Diagram.lower (parents D) (encode F B x D) i) := by
  rw [fields_encode, lower_encode _ _ _ _ hD]
  apply (subgrid_scope hB hx hF he _).shrink (field_le hF _) (field_le hF _)
  · apply iSup_le
    intro j
    refine iSup_le fun h => ?_
    obtain ⟨t,ht,hne⟩ := hD.sorted i j h
    rw [fields_encode]
    exact scope_outside hx ⟨t,ht,Or.inl hne⟩
  rw [← lower_encode F B x D hD]
  exact Diagram.lower_prior (parents D) _ (parents_order _) i

theorem encoded_ordered (hB : B.Infinite) (hB' : Bᶜ.Infinite) (hx : ∀ i, x i ∉ B)
    (hD : Schedule D) (hA : ∀ a, MeasurableSet (A a)) (hF : ∀ a, MeasurableSet (F a))
    (hj : Joint μ A F) (hsub : ∀ i, scope A B x (D i) ≤ scope F B x (D i)) :
    Diagram.Ordered μ (parents D) (encode A B x D) (encode F B x D) := by
  refine ⟨measurable_encode _ _ _ _ hA, measurable_encode _ _ _ _ hF,
    parents_order D, ?_, ?_, encoded_hierarchy hB hx hD hF hj.right, ?_⟩
  · intro i
    rw [fields_encode,fields_encode]
    exact hsub i
  · intro i
    rw [lower_encode _ _ _ _ hD, fields_encode]
    exact strict_le _ _ _ _
  intro i
  rw [fields_encode,lower_encode _ _ _ _ hD,lower_encode _ _ _ _ hD]
  apply split_scope hB hB' hx hA hF hj
  refine iSup_mono fun t => ?_
  obtain ⟨j,_,he⟩ := hD.complete i _ t.prop
  rw [← he]
  exact hsub j

/-- First expose the whole distinguished label diagram. Then one independent
uniform per node, together with that node's labels and direct parents,
suffices to obtain exactly the full joint law. -/
theorem sample_diagram (hB : B.Infinite) (hB' : Bᶜ.Infinite) (hx : ∀ i, x i ∉ B)
    (hD : Schedule D) (hA : ∀ a, MeasurableSet (A a)) (hF : ∀ a, MeasurableSet (F a))
    (hj : Joint μ A F) (hsub : ∀ i, scope A B x (D i) ≤ scope F B x (D i)) :
    ∃ f : Diagram.Rule (parents D) (Code d) (Code d), (∀ i, Measurable (f i)) ∧
      MeasurePreserving (fun z => Diagram.run f (fun _ => false) n z.1 z.2)
        ((μ.map (encode A B x D)).prod (Diagram.uniforms n))
        (μ.map (fun w => (encode F B x D w,encode A B x D w))) :=
  (encoded_ordered hB hB' hx hD hA hF hj hsub).sample_product _

theorem parents_subset (J : Finset (Fin d)) {i : Fin n} (hi : D i ⊆ J) :
    parents D i ⊆ {j | D j ⊆ J} := by
  intro j hj
  obtain ⟨t,_,he⟩ := hj.2
  rw [mem_ofPred_eq,he]
  exact (Finset.erase_subset _ _).trans hi

end Szemeredi.Seeds.Array
