module
public import Revision.XJDouble

/-! Finite control on a smaller open patch by a nested-open-set construction. -/
@[expose] public section
noncomputable section
namespace Katznelson.JointContinuity
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {H X : Type} [TopologicalSpace H] [TopologicalSpace X]
variable {F : H → X → ℝ}

def calm (G : H → X → ℝ) (U : Set H) (a b : ℝ) :=
  ∃ (V : Set H) (D : Finset H), V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧
    ∀ s ∈ V, ∀ x, (∀ t ∈ D, G t x ≤ a) → G s x ≤ b

structure Stage (U : Set H) where
  W : Set H
  K : Finset H
  sub : W ⊆ U
  op : IsOpen W
  has : W.Nonempty

theorem small [CompactSpace H] [CompactSpace X]
    (hF : ∀ s, Continuous (F s)) (hF' : ∀ x, Continuous fun s => F s x)
    {U : Set H} (ho : IsOpen U) (hn : U.Nonempty) {a b : ℝ} (hab : a < b) :
    calm F U a b := by
  classical
  by_contra h
  have aux (A : Stage U) : ∃ (s : H) (x : X), s ∈ A.W ∧
      (∀ t ∈ A.K, F t x ≤ a) ∧ b < F s x := by
    by_contra! hh
    exact h ⟨A.W,A.K,A.sub,A.op,A.has,fun s hs x => hh s x hs⟩
  choose s x hs hx hb using aux
  let step (A : Stage U) : Stage U :=
    ⟨A.W ∩ {t | b < F t (x A)},insert (s A) A.K,fun _ ht => A.sub ht.1,
      A.op.inter (isOpen_lt continuous_const (hF' _)),⟨s A,hs A,hb A⟩⟩
  let z (i : ℕ) := Nat.rec (motive:=fun _ => Stage U) ⟨U,∅,subset_rfl,ho,hn⟩
    (fun _ A => step A) i
  have hm : Monotone (fun i => (z i).K) := monotone_nat_of_le_succ fun _ =>
    Finset.subset_insert _ _
  have ha : Antitone (fun i => (z i).W) := antitone_nat_of_succ_le fun _ =>
    Set.inter_subset_left
  apply hab.not_ge
  refine double_limit hF hF' (fun i => s (z i)) (fun i => x (z i)) ?_ ?_
  · exact fun i j hij => hx _ _ (hm (show i+1 ≤ j from hij) (mem_insert_self _ _))
  intro i j hji
  rcases hji.eq_or_lt with rfl|hji
  · exact (hb _).le
  have hu : s (z i) ∈ (z (j+1)).W := ha (show j+1 ≤ i from hji) (hs _)
  exact (show b < F (s (z i)) (x (z j)) from hu.2).le


end Katznelson.JointContinuity
end
