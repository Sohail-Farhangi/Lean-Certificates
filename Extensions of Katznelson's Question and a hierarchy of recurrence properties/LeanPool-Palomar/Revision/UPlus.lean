module
public import Revision.UFiber
public import Revision.UStep

/-! The return ultrafilters multiply over multiplication of motions, with the later request made on the positive first success set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


attribute [scoped instance] Ultrafilter.addSemigroup
variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {T : G} {Z : Process} {d e : G} {p q : Ultra}

theorem plus (hp : p ∈ Fiber T Z d) (hq : q ∈ Fiber T Z e) :
    p + q ∈ Fiber T Z (d*e) := by
  refine ⟨fun M => ?_,fun W hW => ?_,fun U hU => ?_,fun a => ?_⟩
  · apply (Ultrafilter.eventually_add p q (fun n => M < n)).mpr
    exact Eventually.of_forall fun t => (eventually_mem_set.mpr (hq.1 (M-t))).mono
      (fun s hs => by change M-t < s at hs; omega)
  · apply (Ultrafilter.eventually_add p q (fun n => n ∈ W)).mpr
    exact ((added (P := fun n => n ∈ W) hW).filter_mono hp.2.1).mono fun _ h =>
      h.filter_mono hq.2.1
  · apply (Ultrafilter.eventually_add p q (fun n => T^n ∈ U)).mpr
    obtain ⟨A,hA,B,hB,h⟩ := mem_nhds_prod_iff.mp
      (continuous_mul.continuousAt (x := (d,e)) hU)
    filter_upwards [hp.2.2.1.eventually (eventually_mem_set.mpr hA)] with t ht
    filter_upwards [hq.2.2.1.eventually (eventually_mem_set.mpr hB)] with s hs
    rw [zpow_add]
    exact h (show (T^t,T^s) ∈ A ×ˢ B from ⟨ht,hs⟩)
  apply (Ultrafilter.eventually_add p q a.hit).mpr
  filter_upwards [hp.2.2.2 a,(prepare a.fin a.center).filter_mono hp.2.1] with t ht
    ⟨H,hH,hc,he⟩
  let b : Ask Z := ⟨Z.Part a.A a.F t,ht,H,hH,hc⟩
  filter_upwards [hq.2.2.2 b,he.filter_mono hq.2.1] with s hs h
  refine Z.pos_mono hs (Z.measure_part a.pos a.fin _) ?_
  intro y hy
  obtain ⟨hy₀,hy₁⟩ := Z.mem.mp hy
  refine Z.mem.mpr ⟨(Z.mem.mp hy₀).1,fun f hf => ?_⟩
  obtain ⟨g,hg,hfg⟩ := h f hf
  rw [hfg,Z.add]
  exact (Z.mem.mp (hy₁ g hg)).2 f hf

end Katznelson.Lifting
end
