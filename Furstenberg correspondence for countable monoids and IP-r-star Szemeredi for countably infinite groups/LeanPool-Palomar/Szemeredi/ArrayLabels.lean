module
public import Szemeredi.ArrayGrid

/-!
# Splitting old observations over label observations

Use fresh choices outside the reservoir. The permutations transporting
the distinguished indices act jointly on both arrays.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Array

variable {d : ℕ} {B : Set ℕ} {x : Cell d} {Ω : Type*} {A F : Bits d Ω}

abbrev lower (A : Bits d Ω) (B : Set ℕ) (x : Cell d) (i : Fin d) :=
  field A (allowed B x ∩ {a | a.1 i ≠ x i})

theorem parent_eq (A : Bits d Ω) (B : Set ℕ) (x : Cell d) :
    parent A B x = ⨆ i, lower A B x i := by
  apply le_antisymm
  · apply generateFrom_le
    rintro _ ⟨a,⟨ha,i,hi⟩,rfl⟩
    exact (le_iSup (lower A B x) i) _ (bit_meas A ⟨ha,hi⟩)
  · exact iSup_le fun i => field_mono _ fun a h => ⟨h.1, i, h.2⟩

theorem equal_preimages {S : Set (Addr d)} {T U : Ω → Ω}
    (he : ∀ a ∈ S, T ⁻¹' A a = U ⁻¹' A a) :
    ∀ D, MeasurableSet[field A S] D → T ⁻¹' D = U ⁻¹' D := by
  intro D hD
  induction D, hD using generateFrom_induction (A '' S) with
  | hC D hD _ =>
    obtain ⟨a,ha,rfl⟩ := hD
    exact he a ha
  | empty => simp
  | compl _ _ ih => rw [preimage_compl,preimage_compl,ih]
  | iUnion _ _ ih => rw [preimage_iUnion,preimage_iUnion]; simp_rw [ih]

variable [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def Joint (μ : Measure Ω) (A F : Bits d Ω) : Prop :=
  ∀ σ : Fin d → Equiv.Perm ℕ, (∀ i, finiteSupport (σ i)) →
    ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
      (∀ a, T ⁻¹' A a = A (rename σ a)) ∧ ∀ a, T ⁻¹' F a = F (rename σ a)

omit [IsProbabilityMeasure μ] in
theorem Joint.left (h : Joint μ A F) : Exchangeable μ A := by
  intro σ hs
  obtain ⟨T,hT,ha,_⟩ := h σ hs
  exact ⟨T,hT,ha⟩

omit [IsProbabilityMeasure μ] in
theorem Joint.right (h : Joint μ A F) : Exchangeable μ F := by
  intro σ hs
  obtain ⟨T,hT,_,hf⟩ := h σ hs
  exact ⟨T,hT,hf⟩

/-- Relative independence of the selected label field and the joint lower
fields, given the strict parent label fields. This is (Hlower). -/
theorem split_labels (hB : B.Infinite) (hB' : Bᶜ.Infinite) (hx : ∀ i, x i ∉ B)
    (hA : ∀ a, MeasurableSet (A a)) (hF : ∀ a, MeasurableSet (F a))
    (hj : Joint μ A F) (hsub : parent A B x ≤ parent F B x) :
    RelativeTo μ (node A B x) (parent F B x) (parent A B x) := by
  by_cases hd : d = 0
  · have hp : parent A B x = parent F B x := by
      have he : missesIndex x = ∅ := by
        ext a
        exact ⟨fun ⟨i,_⟩ => by have := i.isLt; omega, False.elim⟩
      simp [parent, field, he]
    rw [hp]
    exact fun _ _ => EventuallyEq.rfl
  let e := Set.Infinite.natEmbedding _ hB'
  let y := fun (t : Cell d) (i : Fin d) => (e (t i)).val
  have hy : ∀ t i, y t i ∉ B := fun t i => (e (t i)).prop
  have hi : Function.Injective y := fun a b h =>
    funext fun i => e.injective (Subtype.ext (congrFun h i))
  let σ := fun (t : Cell d) i => Equiv.swap (x i) (y t i)
  choose T hT hTA hTF using fun t => hj (σ t) (fun _ => swap_finite _ _)
  have hn : ∀ t, (node A B x).comap (T t) = node A B (y t) :=
    fun t => comap_field (hTA t) (swap_allowed hx (hy t))
  have hp : ∀ t, (parent A B x).comap (T t) = parent A B (y t) :=
    fun t => comap_field (hTA t) (swap_parent hx (hy t))
  let H : Replicated μ d :=
    { T := T
      mp := hT
      node := node A B x
      parent := parent A B x
      node_le := field_le hA _
      parent_le := field_mono A inter_subset_left
      outside := fun t => outside A (y t)
      outside_le := fun _ => field_le hA _
      other_le := fun t u h => (hn u).le.trans (node_le_outside A (hy t) (hi.ne h))
      relative := fun t => by
        rw [hn, hp]
        exact subgrid_fields hB hA hj.left _ }
  have ho : OmitsField H (lower F B x) := by
    intro i t u h
    refine equal_preimages ?_
    rintro a ⟨ha,hi'⟩
    change T t ⁻¹' F a = T u ⁻¹' F a
    rw [hTF, hTF]
    apply congrArg F
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases he : j = i
    · subst j
      have hb : a.1 i ∈ B := (mem_insert_iff.mp (ha i)).resolve_left hi'
      change Equiv.swap (x i) (y t i) (a.1 i) = Equiv.swap (x i) (y u i) (a.1 i)
      rw [Equiv.swap_apply_of_ne_of_ne hi' (ne_of_mem_of_not_mem hb (hy t i)),
        Equiv.swap_apply_of_ne_of_ne hi' (ne_of_mem_of_not_mem hb (hy u i))]
    · simp only [rename, σ, y, h j he]
  rw [parent_eq F] at hsub ⊢
  exact local_sampling H _ hd (fun _ => field_le hF _) ho hsub

/-- In a proper hierarchy the entire distinguished old field is
contained in the strict parents. Thus the origin label can be read
from the punctured labels. -/
theorem recover_split (hB : B.Infinite) (hB' : Bᶜ.Infinite) (hx : ∀ i, x i ∉ B)
    (hA : ∀ a, MeasurableSet (A a)) (hF : ∀ a, MeasurableSet (F a))
    (hj : Joint μ A F) (hproper : node A B x ≤ parent F B x)
    {D : Set Ω} (hD : MeasurableSet[node A B x] D) :
    ∃ E, MeasurableSet[parent A B x] E ∧ ∀ᵐ w ∂μ, w ∈ E ↔ w ∈ D := by
  have hsub : parent A B x ≤ parent F B x :=
    (field_mono A inter_subset_left).trans hproper
  exact trace_event _ _ (field_le hF _) ⟨D,hproper _ hD, Eventually.of_forall fun _ => Iff.rfl⟩
    (split_labels hB hB' hx hA hF hj hsub D hD)

end Szemeredi.Seeds.Array
