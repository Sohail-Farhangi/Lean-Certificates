module
public import Revision.URequest

/-! The compact fiber of positive-return ultrafilters above a prescribed motion. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


abbrev Ultra := Ultrafilter ℤ
abbrev baseF (p : Ultra) : Filter ℤ := p

variable {G : Type} [Group G] [TopologicalSpace G] {T : G} {Z : Process} {d : G}

def Fiber (T : G) (Z : Process) (d : G) : Set Ultra :=
  {p | (∀ M : ℤ, {t | M < t} ∈ baseF p) ∧ baseF p ≤ around ∧
    Tendsto (fun t : ℤ => T^t) (baseF p) (𝓝 d) ∧ ∀ a : Ask Z, ∀ᶠ t in baseF p, a.hit t}

theorem has (he : Z.Ergodic) (h : Good T Z d) : (Fiber T Z d).Nonempty := by
  let f := requests T Z d he
  have : f.NeBot := by
    rw [Filter.neBot_iff]
    intro hh
    have h0 : ∅ ∈ f := by rw [hh]; simp
    obtain ⟨U,hU,W,hW,L,a,ht⟩ := h0
    obtain ⟨t,hl,hw,hu,hp⟩ := h _ hU _ hW L _ a.pos _ a.fin a.center
    exact ht t hl hw hu hp
  have hl := Ultrafilter.of_le f
  refine ⟨Ultrafilter.of f,fun M => hl ?_,fun W hW => hl ?_,fun U hU => hl ?_,fun a => hl ?_⟩
  · exact ⟨_,Filter.univ_mem,_,Filter.univ_mem,M,Ask.trivial Z,fun _ hh _ _ _ => hh⟩
  · exact ⟨_,Filter.univ_mem,W,hW,0,Ask.trivial Z,fun _ _ hh _ _ => hh⟩
  · exact ⟨U,hU,_,Filter.univ_mem,0,Ask.trivial Z,fun _ _ _ hh _ => hh⟩
  exact ⟨_,Filter.univ_mem,_,Filter.univ_mem,0,a,fun _ _ _ _ hh => hh⟩

theorem sound {p : Ultra} (hp : p ∈ Fiber T Z d) : Good T Z d := by
  intro U hu W hw L A hA F hF hf
  exact ((eventually_mem_set.mpr (hp.1 L)).and ((eventually_mem_set.mpr (hp.2.1 hw)).and
    ((hp.2.2.1.eventually (eventually_mem_set.mpr hu)).and
      (hp.2.2.2 ⟨A,hA,F,hF,hf⟩)))).exists

theorem compact (T : G) (Z : Process) (d : G) : IsCompact (Fiber T Z d) := by
  have hs : Fiber T Z d =
      {p | ∀ M : ℤ, {t | M < t} ∈ baseF p} ∩
      {p | ∀ W ∈ around, W ∈ baseF p} ∩
      {p | ∀ U ∈ 𝓝 d, {t : ℤ | T^t ∈ U} ∈ baseF p} ∩
      {p | ∀ a : Ask Z, {t | a.hit t} ∈ baseF p} := by
    ext p
    simp only [Fiber,Set.mem_ofPred_eq,Set.mem_inter_iff,and_assoc]
    exact Iff.rfl
  rw [hs]
  simp only [Set.ofPred_forall]
  apply IsClosed.isCompact
  repeat' first | apply IsClosed.inter | (apply isClosed_iInter; intro i) | exact ultrafilter_isClosed_basic _

end Katznelson.Lifting
end
