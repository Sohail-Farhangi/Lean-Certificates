module
public import Witness.Labels
/-! The invariant at a vertex of the auxiliary graph. -/
@[expose] public section
noncomputable section
namespace Witness.PET
open Finset
variable {L G C : Type} [AddCommGroup L] [AddCommGroup G]
  {g : Gauge L} {l : ℕ → L} {P : Set (MapB G)} {s t t' E : Block}
  {v : L} {w : ℕ → L} {δ ε : ℝ} {c d : G → C} {z : ℕ → C} {x y : G} {j : ℕ}

structure Chain (g : Gauge L) (l : ℕ → L) (P : Set (MapB G)) (s : Block) (v : L)
    (δ ε : ℝ) (w : ℕ → L) (j : ℕ) (c : G → C) (x : G) (t : Block) (z : ℕ → C) : Prop where
  last : z j = c x
  proper : ∀ i k, i < k → k ≤ j → z i = z k → ¬g.ok (w k - w i - v) (δ/2)
  past : ∀ i ≤ j, ∃ D ⊆ t, Disjoint D s ∧ g.ok (lab l D - (w j - w i)) (j*ε) ∧
    ∀ p ∈ P, c (x + p D) = z i

theorem Chain.start (h0 : ∀ p ∈ P, p ∅ = 0) :
    Chain g l P s v δ ε w 0 c x t (fun _ => c x) := by
  refine ⟨rfl, fun i k h h' => by omega, ?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  refine ⟨∅, empty_subset _, by simp, ?_, fun p hp => by simp [h0 p hp]⟩
  simpa [lab] using g.zero

theorem Chain.step (h : Chain g l P s v δ ε w j d x t z)
    (h0 : ∀ p ∈ P, p ∅ = 0) (hst : s ⊆ t) (htt : t ⊆ t')
    (he : E ⊆ t') (hb : RightBlock g l t (w (j+1) - w j) ε E)
    (hpos : 0 < ε) (hε : ↑(j+1 : ℕ) * ε ≤ δ/2)
    (hup : ∀ D ⊆ t, Disjoint D s → ∀ p ∈ P, c (y + p (D ∪ E)) = d (x + p D)) :
    Hit g l P s v δ c y t' ∨ ∃ z', Chain g l P s v δ ε w (j+1) c y t' z' := by
  classical
  have hprev (i : ℕ) (hi : i ≤ j) :
      ∃ F ⊆ t', F.Nonempty ∧ Disjoint F s ∧
        g.ok (lab l F - (w (j+1) - w i)) (↑(j+1 : ℕ)*ε) ∧
        ∀ p ∈ P, c (y + p F) = z i := by
    obtain ⟨D,hd,hd',ho,hc⟩ := h.past i hi
    have hdE := hb.2.1.symm.mono_left hd
    refine ⟨D ∪ E, union_subset (hd.trans htt) he, hb.1.mono subset_union_right,
      disjoint_union_left.mpr ⟨hd',hb.2.1.mono_right hst⟩, increment hdE ho hb.2.2,
      fun p hp => (hup D hd hd' p hp).trans (hc p hp)⟩
  by_cases bad : ∃ i ≤ j, z i = c y ∧ g.ok (w (j+1) - w i - v) (δ/2)
  · obtain ⟨i,hi,hc,ho⟩ := bad
    obtain ⟨F,hf,hn,hd,hg,hm⟩ := hprev i hi
    refine .inl ⟨F,hf,⟨hn,hd,?_⟩,fun p hp => (hm p hp).trans hc⟩
    have hg' := g.add hg ho
    rw [sub_add_sub_cancel] at hg'
    exact g.mono hg' (by linarith)
  · refine .inr ⟨fun i => if i ≤ j then z i else c y, by simp, ?_, ?_⟩
    · intro i k hik hk heq ho
      have hi : i ≤ j := by omega
      by_cases hkj : k ≤ j
      · exact h.proper i k hik hkj (by simpa [hi,hkj] using heq) ho
      · obtain rfl : k = j+1 := by omega
        exact bad ⟨i,hi,by simpa [hi] using heq,ho⟩
    · intro i hi
      by_cases hij : i ≤ j
      · obtain ⟨F,hf,_,hd,hg,hm⟩ := hprev i hij
        exact ⟨F,hf,hd,hg,by simpa [hij] using hm⟩
      · obtain rfl : i = j+1 := by omega
        refine ⟨∅, empty_subset _,by simp,?_,fun p hp => by simp [h0 p hp]⟩
        simp only [lab,sum_empty,sub_self]
        exact g.mono g.zero (by positivity)

end Witness.PET
