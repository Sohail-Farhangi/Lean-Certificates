module

public import PMix.Exposure
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # A uniform lower bound from a lower bound at balanced heights -/
@[expose] public section
noncomputable section
open Finset
namespace PMix.Rauzy
variable {α : Type*} [DecidableEq α] [Fintype α] {r : Rows α}
    {N : ℕ} {g : Rows α → (α → ℝ) → ℝ} {R : Finset α}

def Ready (r : Rows α) (g : Rows α → (α → ℝ) → ℝ) (R : Finset α) :=
  ∀ K : ℝ, 1 ≤ K → LowerAt r g R (fun _ ↦ True) K

theorem improve_exists [Nonempty α] (h : ∀ a ∉ R, Ready r g (insert a R))
    {T : ℝ} (hT : 1 ≤ T) : ∃ η, 0 < η ∧ Improved r g R T η := by
  have h₀ : ∀ a : α, ∃ ε : ℝ, 0 < ε ∧ (a ∉ R →
      ∀ p, Reach r p → ∀ x, Tall x → ∀ M : ℝ, 0 < M → Large (insert a R) x M →
      (∀ i, x i ≤ (2*T)*M) → ε ≤ g p x) := by
    intro a
    by_cases ha : a ∈ R
    · exact ⟨1,zero_lt_one,fun hh ↦ (hh ha).elim⟩
    obtain ⟨ε,hε,hg⟩ := h a ha (2*T) (by linarith)
    exact ⟨ε,hε,fun _ p hp ↦ hg p hp trivial⟩
  choose ε hε hh using h₀
  obtain ⟨i,_,hi⟩ := exists_min_image univ ε univ_nonempty
  have ht := zero_lt_one.trans_le hT
  refine ⟨ε i / T,div_pos (hε i) ht,?_⟩
  intro a ha p hp x hx M hM hL hb
  rw [div_mul_cancel₀ _ ht.ne']
  exact (hi a (mem_univ a)).trans (hh a ha p hp x hx M hM hL hb)

theorem Score.exposed_lower [Nonempty α] (S : Score r g) (H : Arena r N)
    (h : ∀ a ∉ R, Ready r g (insert a R)) (K : ℝ) (hK : 1 ≤ K) :
    LowerAt r g R (fun p ↦ Exposed p R) K := by
  let T := K + K ^ R.card
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hu : K ≤ T := le_add_of_nonneg_right (by positivity)
  have hT := hK.trans hu
  obtain ⟨η,hη,hg⟩ := improve_exists h hT
  refine ⟨η,hη,?_⟩
  intro p hp hex x hx M hM hL hb
  obtain ⟨n,hn⟩ := exists_nat_gt ((Fintype.card α : ℝ) * (T*M) - ∑ i, x i)
  have hc : 1 ≤ T - pay R x M := by
    unfold T
    linarith only [pay_le (R := R) hM hx hb,hK]
  apply (le_mul_of_one_le_right hη.le hc).trans
  exact S.budget H hT hη hg hM n hp hex hx hL
    (fun i _ ↦ (hb i).trans (mul_le_mul_of_nonneg_right (by linarith) hM.le))
    (by linarith only [hn])

theorem Score.ready [Nonempty α] (S : Score r g) (H : Arena r N)
    (base : ∀ K : ℝ, 1 ≤ K → LowerAt r g univ (fun p ↦ p = r) K) :
    ∀ R, Ready r g R := by
  classical
  by_contra! bad
  let U := univ.filter fun R ↦ ¬ Ready r g R
  obtain ⟨R,hR,hmax⟩ := exists_max_image U Finset.card
    (by obtain ⟨s,hs⟩ := bad; exact ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩)
  apply (mem_filter.mp hR).2
  intro K hK
  by_cases hu : R = univ
  · subst R
    obtain ⟨ε,hε,hg⟩ := S.pull H.valid (fun p ⟨a,_,_,ha⟩ ↦ (ha (mem_univ a)).elim)
      base N K hK
    exact ⟨ε,hε,fun p hp _ ↦ hg p hp ⟨_,H.home _ hp,rfl⟩⟩
  have h : ∀ a ∉ R, Ready r g (insert a R) := by
    intro a ha
    by_contra hh
    have hi := hmax (insert a R) (mem_filter.mpr ⟨mem_univ _,hh⟩)
    rw [card_insert_of_notMem ha] at hi
    omega
  obtain ⟨i,hi⟩ := not_forall.mp (mt eq_univ_of_forall hu)
  obtain ⟨ε,hε,hg⟩ := S.pull H.valid (fun _ h ↦ h) (S.exposed_lower H h) N K hK
  refine ⟨ε,hε,?_⟩
  intro p hp _
  obtain ⟨q,b,hq,he⟩ := H.showAt p hp i
  exact hg _ hp ⟨q,hq,i,b,he,hi⟩

theorem Score.uniform [Nonempty α] (S : Score r g) (H : Arena r N)
    (base : ∀ K : ℝ, 1 ≤ K → LowerAt r g univ (fun p ↦ p = r) K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, Reach r p → ∀ x, Tall x → ε ≤ g p x := by
  obtain ⟨ε,hε,hg⟩ := S.ready H base ∅ 1 le_rfl
  refine ⟨ε,hε,?_⟩
  intro p hp x hx
  obtain ⟨i,_,hi⟩ := exists_max_image univ x univ_nonempty
  exact hg p hp trivial x hx (x i) (hx.pos i) (fun _ hh ↦ (notMem_empty _ hh).elim)
    (fun j ↦ (hi j (mem_univ j)).trans_eq (one_mul _).symm)

end PMix.Rauzy
