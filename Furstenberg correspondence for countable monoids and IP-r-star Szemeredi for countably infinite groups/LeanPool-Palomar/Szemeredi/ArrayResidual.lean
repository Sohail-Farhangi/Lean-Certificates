module
public import Szemeredi.ArrayExposure

/-! # Local conditional sampling for an equivariant secondary process -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)

theorem countable_grid {I Y : Type} [Countable I] [MeasurableSpace Y] [CountablyGenerated Y] :
    CountablyGenerated (I → Y) := by
  let F := fun a : I × ℕ => (fun x : I → Y => x a.1) ⁻¹' natGeneratingSequence Y a.2
  refine ⟨range F,countable_range _,le_antisymm ?_ ?_⟩
  · change (⨆ i : I, (inferInstance : MeasurableSpace Y).comap (fun x : I → Y => x i)) ≤ _
    refine iSup_le fun i => ?_
    rw [← generateFrom_natGeneratingSequence Y, comap_generateFrom]
    apply generateFrom_le
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact measurableSet_generateFrom (mem_range_self (f := F) (i,n))
  apply generateFrom_le
  rintro _ ⟨a,rfl⟩
  exact measurable_pi_apply a.1 (measurableSet_natGeneratingSequence _)

attribute [local instance] countable_grid

def reserve : Set ℕ := {n | n % 2 = 1}

theorem reserve_infinite : reserve.Infinite := by
  refine (Set.infinite_range_of_injective (f := fun n : ℕ => 2*n+1) ?_).mono ?_
  · intro a b h
    dsimp at h
    omega
  rintro _ ⟨n,rfl⟩
  show (2*n+1)%2 = 1
  omega

theorem reserve_compl : reserveᶜ.Infinite := by
  refine (Set.infinite_range_of_injective (f := fun n : ℕ => 2*n) ?_).mono ?_
  · intro a b h
    dsimp at h
    omega
  rintro _ ⟨n,rfl⟩
  show (2*n)%2 ≠ 1
  omega

variable {d : ℕ} {Ω X Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
  [CountablyGenerated X] [StandardBorelSpace Z] [CountablyGenerated Z] [Nonempty Z]
  {π : Measure (Full d X)} {μ : Measure Ω} [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
  {z : Ω → Source d X} {V : (Fin d → ℕ) → Ω → Cell (Face d) Z}

theorem residual (base : X) (h : Base π) (hz : MeasurePreserving z μ (π.prod (noise _)))
    (hs : ∀ σ : Fin d → Equiv.Perm ℕ, (∀ i, finiteSupport (σ i)) →
      ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧ (∀ w, z (T w) = permute σ (z w)) ∧
        ∀ s w, V s (T w) = V (act σ s) w)
    (hv : ∀ s, Measurable (V s)) (hl : Reads V) :
    ∃ (b : Ω → Cell (Face d) (Array.Code d))
      (read : Cell (Face d) (Array.Code d) → Cell (Face d) Z),
      Graph.Lift.Conditional μ (view base 0 ∘ z) b ∧
      (∀ j, Measurable[field (Array.Code d) (Iic j)] (fun w => read w j)) ∧
      V 0 = read ∘ b := by
  let a := fun s => view base s ∘ z
  let F := fun s w => (a s w,V s w)
  have hF : ∀ u, MeasurableSet (facts F u) :=
    facts_meas fun s => ((view_meas base s).comp hz.measurable).prodMk (hv s)
  have hs' : ∀ σ : Fin d → Equiv.Perm ℕ, (∀ i, finiteSupport (σ i)) →
      ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧ (∀ w, z (T w) = permute σ (z w)) ∧
        ∀ u, T ⁻¹' facts F u = facts F (Array.rename σ u) := by
    intro σ hσ
    obtain ⟨T,hT,ht,hf⟩ := hs σ hσ
    refine ⟨T,hT,ht,fun u => ?_⟩
    have he : F u.1 ∘ T = F (act σ u.1) := by
      funext w
      simp only [F,a,Function.comp_apply,ht,permute,view_permute,hf]
      rfl
    rw [facts,← preimage_comp,he]
    rfl
  have he : Array.Exchangeable μ (facts F) := by
    intro σ hσ
    obtain ⟨T,hT,_,hU⟩ := hs' σ hσ
    exact ⟨T,hT,hU⟩
  let b := Array.record (facts F) reserve 0
  have ha : Reads a := fun _ _ _ he _ => view_agree _ he _
  have hc : Graph.Lift.Conditional μ (a 0) b := by
    refine Array.local_copies reserve_infinite reserve_compl (fun _ => ?_) hF he
      (copies base h hz hs') ?_ (visible_mono z _) ((view_meas _ _).comp hz.measurable)
      (visible_obs _ _ _)
    · exact Nat.zero_ne_one
    intro j
    rw [← visible_obs base]
    exact (ha.visible (F := F) reserve_infinite.nonempty measurable_fst (fun _ => rfl)).comap_le
  have hr : ∀ j : Face d, Measurable[Graph.Lift.obs b j] (fun w => V 0 w j) := by
    unfold b
    rw [Array.record_field]
    exact fun _ => hl.visible (F := F) reserve_infinite.nonempty measurable_snd (fun _ => rfl)
  choose r mr er using fun j => (hr j).exists_eq_measurable_comp
  refine ⟨b,fun w j => r j (w j),hc,fun j => ?_,funext fun w => funext fun j => congrFun (er j) w⟩
  exact (mr j).comp (measurable_iff_comap_le.mpr
    (le_localField (coordinate (Array.Code d)) (mem_Iic.mpr le_rfl)))

end Szemeredi.Seeds.Grid
