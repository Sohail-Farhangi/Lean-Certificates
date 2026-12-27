module
public import Szemeredi.ArrayPacket

/-! # The exposed process in the enlarged coupling is replicated -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)

variable {d : ℕ} {X Ω : Type} [MeasurableSpace X] [m₀ : MeasurableSpace Ω]
  {x y : Fin d → ℕ} {π : Measure (Full d X)} {μ : Measure Ω}

theorem info_lower (X : Type) [MeasurableSpace X] (s : Fin d → ℕ) (j : Face d) :
    Graph.lower (fun i => info X (cell s i)) j = priorInfo X (cell s j) := by
  unfold priorInfo
  rw [← slab_lower X id s j,← slab_lower unitInterval active s j]
  simp only [Graph.lower,localField,info,MeasurableSpace.prod,
    MeasurableSpace.comap_iSup,iSup_sup_eq]

abbrev visible (z : Ω → Source d X) (s : Fin d → ℕ) (j : Face d) :=
  (info X (cell s j)).comap z

omit m₀ in
theorem visible_lower (z : Ω → Source d X) (s : Fin d → ℕ) (j : Face d) :
    Graph.lower (visible z s) j = (priorInfo X (cell s j)).comap z := by
  rw [← info_lower]
  simp only [Graph.lower,localField,visible,MeasurableSpace.comap_iSup]

omit m₀ in
theorem visible_obs (base : X) (z : Ω → Source d X) (s : Fin d → ℕ) :
    Graph.Lift.obs (view base s ∘ z) = visible z s := by
  funext j
  rw [visible,← view_field base]
  simp only [Graph.Lift.obs,observed,MeasurableSpace.comap_comp,Function.comp_def]

omit m₀ in
theorem visible_mono (z : Ω → Source d X) (s : Fin d → ℕ) : Monotone (visible z s) :=
  fun _ _ h => MeasurableSpace.comap_mono (info_mono X (cell_mono s h))

def permute (σ : Fin d → Equiv.Perm ℕ) (z : Source d X) : Source d X :=
  (z.1 ∘ rename σ,z.2 ∘ rename (evenAt σ))

def act (σ : Fin d → Equiv.Perm ℕ) (x : Fin d → ℕ) : Fin d → ℕ :=
  fun i => σ i (x i)

omit m₀ in
theorem visible_transform (base : X) {z : Ω → Source d X} {T : Ω → Ω}
    {σ : Fin d → Equiv.Perm ℕ} (ht : ∀ w, z (T w) = permute σ (z w)) (j : Face d) :
    (visible z x j).comap T = visible z (act σ x) j := by
  rw [← visible_obs base,← visible_obs base,Graph.Lift.obs,observed,MeasurableSpace.comap_comp]
  have he : (fun w => (view base x ∘ z) w j) ∘ T =
      fun w => (view base (act σ x) ∘ z) w j := by
    funext w
    simp only [Function.comp_apply,ht,permute,view_permute]
    rfl
  rw [he]

variable [IsProbabilityMeasure π] [IsProbabilityMeasure μ]

theorem Base.info_relative (h : Base π) (u : Node d) :
    RelativeTo (π.prod (noise (Node d))) (info X u) (exterior X u) (priorInfo X u) :=
  (h.slab_relative u).tensor (auxiliary_slab u) (Graph.Hierarchy.field_le _ _)
    (Graph.Hierarchy.field_le _ _) (Graph.Hierarchy.field_le _ _)
    (Graph.Hierarchy.field_le _ _) past_rest past_rest

theorem copies {z : Ω → Source d X} {F : Array.Bits d Ω}
    (base : X) (h : Base π) (hz : MeasurePreserving z μ (π.prod (noise _)))
    (hs : ∀ σ : Fin d → Equiv.Perm ℕ, (∀ i, finiteSupport (σ i)) →
      ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧ (∀ w, z (T w) = permute σ (z w)) ∧
        ∀ a, T ⁻¹' F a = F (Array.rename σ a)) (j : Face d) :
    Nonempty (Array.Copies μ F j.val (fun y => visible z y j)
      (fun y => Graph.lower (visible z y) j)) := by
  refine ⟨{
    le := fun x => (MeasurableSpace.comap_mono (info_le _ _)).trans hz.measurable.comap_le
    parent := fun x => Graph.Split.below_self _ (visible_mono z x) j
    exterior := fun x => (exterior X (cell x j)).comap z
    bound := fun x => (MeasurableSpace.comap_mono (paired_le (Graph.Hierarchy.field_le _ _)
      (Graph.Hierarchy.field_le _ _))).trans hz.measurable.comap_le
    other := ?_
    relative := ?_
    swap := ?_ }⟩
  · rintro x y ⟨i,hi,hne⟩
    refine MeasurableSpace.comap_mono (info_exterior X fun hxy => hne ?_)
    have he := hxy i (x i) (by simp [hi])
    simpa [hi] using he
  · intro x
    rw [visible_lower]
    exact Graph.lift_relative hz (h.info_relative _) (info_le _ _)
      (paired_le (Graph.Hierarchy.field_le _ _) (Graph.Hierarchy.field_le _ _))
      (paired_le (Graph.Hierarchy.field_le _ _) (Graph.Hierarchy.field_le _ _))
  intro x y
  let σ := fun i => Equiv.swap (x i) (y i)
  obtain ⟨T,hT,ht,hf⟩ := hs σ (fun _ => swap_finite _ _)
  have he : ∀ i, (visible z x i).comap T = visible z y i := by
    intro i
    rw [visible_transform base ht, show act σ x = y from funext fun _ => Equiv.swap_apply_left _ _]
  exact ⟨T,hT,he j,by simp only [Graph.lower,localField,MeasurableSpace.comap_iSup,he],hf⟩

end Szemeredi.Seeds.Grid
