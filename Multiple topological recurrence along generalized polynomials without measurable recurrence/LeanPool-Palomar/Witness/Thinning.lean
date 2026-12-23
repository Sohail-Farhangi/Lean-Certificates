module
public import Witness.Streams
public import Witness.PhaseStep
/-! Preserve richness while making every finite union good for every phase. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset
variable {L : Type} [AddCommGroup L] {g : Gauge L} {l : ℕ → L}

theorem phase_thin (graphs : Graphs g) (hl : Rich g l) {P : Set (MapB (Far ℝ))}
    (hP : P.Finite) (h : ∀ p ∈ P, Poly p) {γ : ℝ} (hg : 0 < γ) :
    ∃ b : Blocks, Rich g (regroup b l) ∧ ∀ p ∈ P, ∀ D, CloseZ γ (p (b D)) := by
  let req := fun (j : ℕ) (D E : Block) =>
    g.ok (lab l E - l j) (1 / (j + 1 : ℝ)) ∧
    ∀ F ⊆ D, ∀ p ∈ P, CloseZ (allowance γ (j+1) - allowance γ j) (p (F ∪ E) - p F)
  have step (j : ℕ) (D : Block) : ∃ E, E.Nonempty ∧ Disjoint E D ∧ req j D E := by
    obtain ⟨E,he,hh⟩ := phase_step graphs hl hP h D (l j)
      (show (0 : ℝ) < 1 / (j + 1 : ℝ) by positivity) (sub_pos.mpr (allowance_inc hg j))
    exact ⟨E,he.1,he.2.1,he.2.2,hh⟩
  obtain ⟨b,hb⟩ := block_stream step
  refine ⟨b,hl.perturb fun i => (hb i).1,?_⟩
  intro p hp D
  obtain ⟨j,hD⟩ := exists_nat_subset_range D
  suffices CloseZ (allowance γ j) (p (b D)) from this.mono (allowance_lt hg j).le
  induction j generalizing D with
  | zero =>
    have hd : D = ∅ := by simpa using hD
    rw [hd,b.empty,(h p hp).1,allowance]
    exact .zero (half_pos hg)
  | succ j ih =>
    have hprev : D.erase j ⊆ range j := by
      intro i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      have hl := mem_range.mp (hD hi)
      exact mem_range.mpr (by omega)
    have h₁ := ih (D.erase j) hprev
    by_cases hj : j ∈ D
    · have h₂ := (hb j).2 _ (b.mono hprev) p hp
      have hc := h₂.add h₁
      rw [sub_add_cancel, sub_add_cancel, ← b.union, union_comm, singleton_union,
        insert_erase hj] at hc
      exact hc
    · rw [erase_eq_of_notMem hj] at h₁
      exact h₁.mono (allowance_inc hg j).le
end Witness
