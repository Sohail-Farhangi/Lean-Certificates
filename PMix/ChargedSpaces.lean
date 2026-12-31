module

public import PMix.Heavy

/-! # A finite family of minimal dimensional subspaceCharged subspaces -/
@[expose] public section
noncomputable section
open MeasureTheory Set Function Module
namespace PMix.Window

variable {X ι E : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : X → E} {D : Submodule ℝ E → Prop}

def subspaceCharged (μ : Measure X) (F : X → E) (V : Submodule ℝ E) :=
  0 < μ.real (F ⁻¹' (V : Set E))

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] in
theorem subspaceCharged.exists_point {V : Submodule ℝ E} (h : subspaceCharged μ F V) :
    ∃ x, F x ∈ V := by
  by_contra! hn
  have he : F ⁻¹' (V : Set E) = ∅ := eq_empty_iff_forall_notMem.mpr hn
  simp [subspaceCharged,he] at h

theorem minimal_charged (hD : ∀ U V, U ≤ V → D V → D U)
    (hp : ∃ V, D V ∧ subspaceCharged μ F V) :
    ∃ n : ℕ, (∃ V, D V ∧ finrank ℝ V = n ∧ subspaceCharged μ F V) ∧
      {V | D V ∧ finrank ℝ V = n}.Pairwise
        (AEDisjoint μ on fun V ↦ F ⁻¹' (V : Set E)) := by
  classical
  let P := fun n ↦ ∃ V, D V ∧ finrank ℝ V = n ∧ subspaceCharged μ F V
  have hn : ∃ n, P n := by obtain ⟨V,hv,hp⟩ := hp; exact ⟨_,V,hv,rfl,hp⟩
  refine ⟨Nat.find hn,Nat.find_spec hn,?_⟩
  rintro V ⟨hv,he⟩ W ⟨_,hw⟩ hne
  have ha : ¬ subspaceCharged μ F (V ⊓ W) := by
    intro hh
    have ht : Nat.find hn ≤ finrank ℝ (V ⊓ W : Submodule ℝ E) :=
      Nat.find_min' hn ⟨V ⊓ W,hD _ _ inf_le_left hv,rfl,hh⟩
    have hl := Submodule.finrank_mono (show V ⊓ W ≤ V from inf_le_left)
    have hm := le_antisymm hl (he.trans_le ht)
    have hv' := Submodule.eq_of_le_of_finrank_eq inf_le_left hm
    have hq := Submodule.eq_of_le_of_finrank_eq inf_le_right (hm.trans (he.trans hw.symm))
    exact hne (hv'.symm.trans hq)
  have ht := le_antisymm (le_of_not_gt ha) measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp ht

variable [MetricSpace X] [BorelSpace X] [Fintype ι]

theorem finite_charged {L : WalkLaw ι X} (hL : L.push μ = μ) (hF : Continuous F)
    (hD : ∀ U V, U ≤ V → D V → D U) (hp : ∃ V, D V ∧ subspaceCharged μ F V)
    (T : ι → Submodule ℝ E → Submodule ℝ E)
    (hdim : ∀ i V, finrank ℝ (T i V) = finrank ℝ V)
    (hpre : ∀ i (V : Submodule ℝ E), L.move i ⁻¹' (F ⁻¹' (V : Set E)) = F ⁻¹' (T i V : Set E))
    (ht : ∀ i V, D V → D (T i V)) :
    ∃ s : Set (Submodule ℝ E), s.Finite ∧ s.Nonempty ∧
      (∀ V ∈ s, D V ∧ subspaceCharged μ F V) ∧ ∀ i, MapsTo (T i) s s := by
  obtain ⟨n,⟨V,hv,hn,hv'⟩,hd⟩ := minimal_charged hD hp
  have hm (V : Submodule ℝ E) : MeasurableSet (F ⁻¹' (V : Set E)) :=
    (V.closed_of_finiteDimensional.preimage hF).measurableSet
  obtain ⟨c,hc,hmax,hfin,hne⟩ := heavy_max hm hd (u := V) ⟨hv,hn⟩ hv'
  refine ⟨_,hfin,hne,fun _ h ↦ ⟨h.1.1,hc.trans_eq h.2.symm⟩,?_⟩
  rintro i W ⟨⟨hw,he⟩,hmw⟩
  refine ⟨⟨ht i _ hw,(hdim _ _).trans he⟩,?_⟩
  rw [← hpre]
  apply Eq.trans _ hmw
  apply WalkLaw.max_fixed hL (hm W)
  intro j
  rw [hpre,hmw]
  exact hmax _ ⟨ht _ _ hw,(hdim _ _).trans he⟩

end PMix.Window
