module

public import PCoeff.GridBalls

/-! # A maximal finite packing supplies a cover -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Upper
open Real Metric
open scoped Classical
variable {H C r b t : ℝ} {s : Set (Space d)} {ι : Type*} [Fintype ι]


theorem add_one {E : Finset (Space d)} {x : Space d}
    (hp : apart b E) (h : ∀ y ∈ E, 2*b < dist x y) : apart b (insert x E) := by
  intro a ha c hc he
  rcases Finset.mem_insert.mp ha with rfl|ha' <;> rcases Finset.mem_insert.mp hc with rfl|hc'
  · exact False.elim (he rfl)
  · exact h _ hc'
  · rw [dist_comm]; exact h _ ha'
  · exact hp ha' hc' he

theorem select (hb : 0 < b)
    (h : ∀ E : Finset (Space d), (E : Set _) ⊆ s → apart b E → E.card ≤ t) :
    ∃ E : Finset (Space d), (E.card:ℝ) ≤ t ∧ s ⊆ ⋃ y : E, closedBall y.val (2*b) := by
  let S : Set ℕ := {n | ∃ E : Finset (Space d), (E : Set _) ⊆ s ∧ apart b E ∧ E.card = n}
  have h₀ : S.Nonempty := ⟨0,∅,by simp,by simp [apart,Set.Pairwise],rfl⟩
  have hu : BddAbove S := by
    refine ⟨⌊t⌋₊,?_⟩
    rintro _ ⟨E,he,hp,rfl⟩
    exact Nat.le_floor (h E he hp)
  obtain ⟨E,he,hp,hm⟩ := Nat.sSup_mem h₀ hu
  refine ⟨E,h E he hp,fun x hx ↦ ?_⟩
  by_contra h'
  have hn : ∀ y ∈ E, 2*b < dist x y := fun y hy ↦
    lt_of_not_ge fun hl ↦ h' (mem_iUnion.mpr ⟨⟨y,hy⟩,mem_closedBall.mpr hl⟩)
  have hx' : x ∉ E := fun hh ↦ by simpa using lt_trans (by positivity : 0 < 2*b) (hn x hh)
  have hi : (↑(insert x E) : Set _) ⊆ s :=
    fun _ ha ↦ (Finset.mem_insert.mp ha).elim (fun e ↦ e.symm ▸ hx) (fun h ↦ he h)
  have hh := le_csSup hu (show (insert x E).card ∈ S from
    ⟨_,hi,add_one hp hn,rfl⟩)
  rw [Finset.card_insert_of_notMem hx',hm] at hh
  exact Nat.not_succ_le_self _ hh

end Upper

end Radial

end PMix.Fixed
