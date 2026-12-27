module
public import Revision.UWTest

/-! A single finite-dimensional observation controls an entire identity neighborhood. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Spectral
open TopologicalSpace InnerProductSpace Module
open scoped ENNReal RealInnerProductSpace

namespace Test
variable {K : Type} [Group K] [TopologicalSpace K]

def combine (p q : Test K) : Test K where
  E := p.E × q.E
  ring := inferInstance
  alg := inferInstance
  fd := inferInstance
  rep := p.rep.prod q.rep
  cont := p.cont.prodMk q.cont
  unitary k := by
    rw [MonoidHom.prod_apply,Prod.norm_def]
    exact max_le (p.unitary k) (q.unitary k)

def trivial (K : Type) [Group K] [TopologicalSpace K] : Test K where
  E := ℝ
  ring := inferInstance
  alg := inferInstance
  fd := inferInstance
  rep := 1
  cont := continuous_const
  unitary _ := norm_one.le

theorem join (F : Finset (Test K)) :
    ∃ p : Test K, ∀ g, p.rep g = 1 → ∀ q ∈ F, Test.rep q g = 1 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨trivial K,by simp⟩
  | insert b F _ ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨combine p b,fun g h q hq => ?_⟩
    change (p.rep g,b.rep g) = (1,1) at h
    rcases Finset.mem_insert.mp hq with rfl|h'
    · exact congrArg Prod.snd h
    exact hp g (congrArg Prod.fst h) q h'

end Test
variable {K : Type} [Group K] [MetricSpace K] [CompactSpace K] [IsTopologicalGroup K]

theorem narrow {U : Set K} (hu : U ∈ 𝓝 1) :
    ∃ p : Test K, ∀ g, p.rep g = 1 → g ∈ U := by
  let V := interior U
  let O (p : Test K) := {g | p.rep g ≠ 1}
  have hh : Vᶜ ⊆ ⋃ p, O p := fun g hg =>
    Set.mem_iUnion.mpr (separating (g:=g) (fun he => hg (he ▸ mem_interior_iff_mem_nhds.mpr hu)))
  obtain ⟨F,hF⟩ := isOpen_interior.isClosed_compl.isCompact.elim_finite_subcover O
    (fun p => isOpen_ne_fun p.cont continuous_const) hh
  obtain ⟨p,hp⟩ := Test.join F
  refine ⟨p,fun g h => interior_subset ?_⟩
  by_contra hn
  obtain ⟨q,hq,hg⟩ := Set.mem_iUnion₂.mp (hF hn)
  exact hg (hp g h q hq)


end Spectral

end Katznelson.Lifting
end
