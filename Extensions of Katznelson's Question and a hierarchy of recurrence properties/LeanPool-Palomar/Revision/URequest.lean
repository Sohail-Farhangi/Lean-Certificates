module
public import Revision.UProcess

/-! Ergodicity combines finitely many return requests without lowering the required positivity to nonemptiness. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


structure Ask (Z : Process) where
  A : Set Z.Y
  pos : Z.Pos A
  F : Set Time
  fin : F.Finite
  center : ∀ p ∈ F, IntegralCentered p

namespace Ask
variable {Z : Process}

def hit (a : Ask Z) (t : ℤ) := Z.Pos (Z.Part a.A a.F t)

def trivial (Z : Process) : Ask Z :=
  ⟨Set.univ,⟨MeasurableSet.univ,by simp⟩,∅,Set.finite_empty,by simp⟩

theorem narrow (a : Ask Z) {B : Set Z.Y} {H : Set Time}
    (j : ℤ) (hb : B ⊆ Z.R j ⁻¹' a.A) (hs : a.F ⊆ H) {t : ℤ}
    (ht : Z.Pos (Z.Part B H t)) : a.hit t := by
  apply Z.pos_move ht (Z.measure_part a.pos a.fin t) j
  intro y hy
  obtain ⟨h,h'⟩ := Z.mem.mp hy
  refine Z.mem.mpr ⟨hb h,fun f hf => ?_⟩
  rw [← Z.add,add_comm,Z.add]
  exact hb (h' _ (hs hf))

theorem common (h : Z.Ergodic) (a b : Ask Z) :
    ∃ c : Ask Z, ∀ t, c.hit t → a.hit t ∧ b.hit t := by
  obtain ⟨k,hk⟩ := h _ _ a.pos b.pos
  refine ⟨⟨_,hk,a.F ∪ b.F,a.fin.union b.fin,fun f hf =>
    hf.elim (a.center _) (b.center _)⟩,fun t ht => ?_⟩
  exact ⟨a.narrow 0 (fun y hy => by change Z.R 0 y ∈ a.A; rw [Z.zero]; exact hy.1)
    Set.subset_union_left ht, b.narrow k Set.inter_subset_right Set.subset_union_right ht⟩

end Ask

variable {G : Type} [Group G] [TopologicalSpace G] (T : G) (Z : Process) (d : G)

def requests (he : Z.Ergodic) : Filter ℤ where
  sets := {P | ∃ U ∈ 𝓝 d, ∃ W ∈ around, ∃ (L : ℤ) (a : Ask Z),
    ∀ t : ℤ, L < t → t ∈ W → T^t ∈ U → a.hit t → t ∈ P}
  univ_sets := ⟨_,Filter.univ_mem,_,Filter.univ_mem,0,Ask.trivial Z,by simp⟩
  sets_of_superset := by
    rintro P Q ⟨U,hU,W,hW,L,a,h⟩ hs
    exact ⟨U,hU,W,hW,L,a,fun t hl hw hu hh => hs (h _ hl hw hu hh)⟩
  inter_sets := by
    rintro P Q ⟨U,hU,W,hW,L,a,h⟩ ⟨V,hV,H,hH,M,b,k⟩
    obtain ⟨c,hc⟩ := Ask.common he a b
    refine ⟨U ∩ V,inter_mem hU hV,W ∩ H,inter_mem hW hH,max L M,c,fun t ht hm hu hh => ?_⟩
    exact ⟨h _ (max_lt_iff.mp ht).1 hm.1 hu.1 (hc t hh).1,
      k _ (max_lt_iff.mp ht).2 hm.2 hu.2 (hc t hh).2⟩

end Katznelson.Lifting
end
