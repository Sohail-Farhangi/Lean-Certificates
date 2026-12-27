module
public import Revision.TraceCopies
public import Revision.LogRate

/-! Uniform rigidity implies zero topological entropy, without a variational principle. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


open UniformSpace SetRel Dynamics
open scoped Uniformity
variable {X : Type} [UniformSpace X] {T : X → X}

theorem zero_of_rigid [Nonempty X] [CompactSpace X]
    (hc : Continuous T) (hr : Rigid T) : coverEntropy T Set.univ = 0 := by
  refine le_antisymm ?_ (coverEntropy_nonneg _ Set.univ_nonempty)
  apply iSup_le
  intro U
  refine iSup_le fun hU => ?_
  by_contra! hpos
  obtain ⟨ε,he,hhigh⟩ := EReal.exists_between_coe_real hpos
  have he' : 0 < ε := by exact_mod_cast he
  obtain ⟨W,hw,hws,hwu⟩ := comp_symm_of_uniformity hU
  obtain ⟨O,ho,how⟩ := comp_mem_uniformity_sets hw
  obtain ⟨V,hv,hvs,hvo⟩ := comp_symm_of_uniformity ho
  have : SetRel.IsSymm W := ⟨fun _ _ => hws⟩
  have : SetRel.IsSymm V := ⟨fun _ _ => hvs⟩
  have hs : (V ○ V) ○ (V ○ V) ⊆ W := by
    rintro ⟨x,y⟩ ⟨a,h₁,h₂⟩
    exact how (mem_comp.mpr ⟨a,hvo h₁,hvo h₂⟩)
  have hi : Set.MapsTo T Set.univ Set.univ := Set.mapsTo_univ _ _
  obtain ⟨s,hc'⟩ := exists_isDynCoverOf_of_isCompact_uniformContinuous
    isCompact_univ (CompactSpace.uniformContinuous_of_continuous hc) hv 1
  obtain ⟨k,hk,hsmall⟩ := small_rate s.card he'
  obtain ⟨n,hn,hrepeat⟩ := keep_copies hr hv k
  obtain ⟨t,ht,hcard⟩ := IsDynCoverOf.iterate_le_pow hi n hc'
  rw [one_mul] at ht
  have htrace : IsDynCoverOf T Set.univ W (n*k) t :=
    SetRel.IsCover.mono_entourage (copy_entourage hs hn hrepeat) ht
  have he₁ := coverEntropyEntourage_antitone T Set.univ hwu
  have he₂ := IsDynCoverOf.coverEntropyEntourage_le_log_card_div hi
    (Nat.mul_pos hn hk).ne' htrace
  exact (not_lt.mpr (he₁.trans he₂)) (lt_trans (hsmall n hn _ hcard) hhigh)

end Katznelson.ZeroCase
end
