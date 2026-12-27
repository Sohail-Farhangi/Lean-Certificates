module
public import Revision.XVGenerate
public import Revision.XVSquare
public import Revision.XVAll

/-! The compact right-topological polynomial return theorem for jointly intersective families. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [Right G]
    {g : R} {u : Filter ℤ}

open Lifting.Averaging.Positive
variable {F : List (Polynomial ℤ)}

theorem value_rat (p : Polynomial ℤ) (n : ℤ) : value (rational p) n = p.eval n := by
  rw [value,eval_rat,Int.floor_intCast]

theorem tower_return (h : JointRoot F) (S : Tower G) (a : G) :
    ∃ v : Filter ℤ, v.NeBot ∧ ∀ p ∈ F, Tendsto (fun n : ℤ => a ^ p.eval n) v (𝓝 1) := by
  obtain ⟨w,hw,hF⟩ := initial h
  obtain ⟨r,hr⟩ := has_generator w
  have hd (p) (hp : p ∈ F) : r ∣ rational p := (hr _).mp (hF p hp)
  by_cases e : r = 0
  · refine ⟨w,hw,fun p hp => ?_⟩
    have hp' := hd p hp
    rw [e,zero_dvd_iff] at hp'
    simp only [← value_rat p,hp',value_zero,zpow_zero]
    exact tendsto_const_nhds
  have h0 := positive hr e
  have hs := coprime (radical_generator hr e)
  have hgood : Good r w := fun q hq => (hr _).mpr hq
  obtain ⟨v,hv,_,ht⟩ := simultaneous_returns S a hgood h0 hs
  refine ⟨v,hv,fun p hp => ?_⟩
  simpa only [value_rat] using ht _ (hd p hp)

theorem tower_hit (h : JointRoot F) (S : Tower G) (a : G) (U : Set G) (ho : IsOpen U)
    (he : 1 ∈ U) : ∃ n : ℤ, ∀ p ∈ F, a ^ p.eval n ∈ U := by
  obtain ⟨v,hv,ht⟩ := tower_return h S a
  exact ((List.finite_toSet F).eventually_all.mpr
    (fun p hp => (ht p hp).eventually (ho.eventually_mem he))).exists


end Katznelson.Layers
end
