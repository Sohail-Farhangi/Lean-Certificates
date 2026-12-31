module

public import PCoeff.NewLabel

/-! # A uniform bonus at bounded height cost -/
@[expose] public section
noncomputable section
open PMix.Rauzy Finset Filter
namespace PMix.Fixed.Speed

variable {α : Type*} [DecidableEq α] {r p q : Rows α} {N n : ℕ}
  {g : Rows α → (α → ℝ) → ℝ} {M D K T η : ℝ} {R : Finset α} {x : α → ℝ}

variable [Fintype α] [Nonempty α] {Q : Qualifies α}

theorem prepare (H : Arena r N)
    (base : ∀ K : ℝ, 1 ≤ K → Lower r Q univ (fun p ↦ p = r) K) :
    ∀ R, Prepared r Q R := by
  classical
  by_contra! bad
  let U := univ.filter fun R ↦ ¬ Prepared r Q R
  obtain ⟨R,hR,hmax⟩ := exists_max_image U Finset.card
    (by obtain ⟨s,hs⟩ := bad; exact ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩)
  apply (mem_filter.mp hR).2
  intro K hK
  by_cases hu : R = univ
  · subst R
    obtain ⟨ε,hε,hg⟩ := pull H.valid (fun p ⟨a,_,_,ha⟩ ↦ (ha (mem_univ a)).elim)
      base N K hK
    refine ⟨ε,hε,?_⟩
    filter_upwards [hg] with D hD M g S V p hp _
    exact hD _ _ S V p hp ⟨_,H.home _ hp,rfl⟩
  have h : ∀ a ∉ R, Prepared r Q (insert a R) := by
    intro a ha
    by_contra hh
    have hi := hmax (insert a R) (mem_filter.mpr ⟨mem_univ _,hh⟩)
    rw [card_insert_of_notMem ha] at hi
    omega
  obtain ⟨i,hi⟩ := not_forall.mp (mt eq_univ_of_forall hu)
  obtain ⟨ε,hε,hg⟩ := pull H.valid (fun _ h ↦ h) (exposed H h) N K hK
  refine ⟨ε,hε,?_⟩
  filter_upwards [hg] with D hD M g S V p hp _
  obtain ⟨q,b,hq,he⟩ := H.showAt p hp i
  exact hD _ _ S V _ hp ⟨q,hq,i,b,he,hi⟩

theorem uniform (H : Arena r N)
    (base : ∀ K : ℝ, 1 ≤ K → Lower r Q univ (fun p ↦ p = r) K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ D : ℝ in atTop, ∀ M g, Local r M D g → Q M D g →
      ∀ p, Reach r p → ∀ x, Tall x → (∀ i, x i ≤ M) → ε ≤ g p x := by
  obtain ⟨ε,hε,hg⟩ := prepare H base ∅ 1 le_rfl
  refine ⟨ε,hε,?_⟩
  filter_upwards [hg] with D hD M g S V p hp x hx hh
  exact hD _ _ S V _ hp trivial x hx (fun _ ha ↦ (notMem_empty _ ha).elim)
    (fun i ↦ (hh i).trans_eq (one_mul _).symm)

end PMix.Fixed.Speed
