module
public import Revision.ACharacters
public import Revision.ALimit

/-! The single-frequency test annihilates the annihilator of the subgroup of limit points. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open UnitAddTorus
variable {d : Type} [Fintype d]

variable {V : Times} (h : Windows V) (x : UnitAddTorus d)

theorem detects (m : d → ℤ)
    (hm : ∀ a : poolGroup h x, mFourier m a.val = 1) : mFourier m x = 1 := by
  obtain ⟨n,hn,ht⟩ := h.turn (angle m x)
  obtain ⟨u,_,φ,hφ,hu⟩ := isCompact_univ.tendsto_subseq
    (x:=fun i => n i • x) (fun _ => Set.mem_univ _)
  have hh : u ∈ poolGroup h x := by
    apply Set.mem_iInter.mpr
    intro i
    refine isClosed_closure.mem_of_tendsto hu ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop i)] with j hj
    exact subset_closure ⟨_,h.anti hj (hn _),rfl⟩
  have hp := ((mFourier m).continuous.tendsto _).comp hu
  have h1 : mFourier m u = 1 := hm ⟨u,hh⟩
  rw [h1] at hp
  have he := (ch_cont 1).continuousAt.tendsto.comp (ht.comp hφ.tendsto_atTop)
  have hs := hp.mul (tendsto_const_nhds (x:=mFourier m x))
  rw [one_mul] at hs
  rw [ch_zero] at he
  apply tendsto_nhds_unique hs
  simpa only [comp_def,harmonic,angle_int,add_smul,one_smul,ch_add'] using he

end Katznelson.Lifting.Averaging
end
