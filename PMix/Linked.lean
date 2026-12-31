module

public import PMix.FamilyBill

/-! # The two deterministic transitions for lattice address sets -/
@[expose] public section
noncomputable section
open Matrix Finset PMix.Wedge
open scoped Matrix Classical
namespace PMix.Window

variable {k : ℕ} {h : Row k} {δ θ B K η : ℝ} {M : Square k}
    {p s : Finset (Row k)} {n : ℕ}

def stepLink (η : ℝ) (h : Row k) (M : Square k) (u v : Row k) :=
  Grid v ∧ ∃ t, close η t h u ∧ close η t (h ᵥ* M) v

def Linked (η : ℝ) (h : Row k) (M : Square k) (p s : Finset (Row k)) :=
  ∀ v ∈ s, ∃ u ∈ p, stepLink η h M u v

theorem Linked.short (hc : Linked η h M p s)
    (hh : Direction δ h) (hm : Admissible δ M) (hs : Stretch B M) (hg : LatticeAction M)
    (hp : ∀ u ∈ p, Grid u) (hη : (B+1)*η < 1) (θ : ℝ) :
    ∑ v ∈ s, cost θ (h ᵥ* M) v ≤ ∑ u ∈ p, cost θ (h ᵥ* M) (u ᵥ* M) := by
  refine family_bound _ ((hh.image hm).cost_nonneg θ) (stepLink η h M) _ hc ?_
  intro u hu
  have hsub : s.filter (stepLink η h M u) ⊆ {u ᵥ* M} := by
    intro v hv
    obtain ⟨hv',t,h₁,h₂⟩ := (mem_filter.mp hv).2
    exact mem_singleton.mpr (h₁.unique h₂ hs hg (hp u hu) hv' hη)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun v _ _ ↦ (hh.image hm).cost_nonneg θ v))
  exact (sum_singleton _ _).le

theorem Linked.gap (hc : Linked η h M p s)
    (hh : Direction δ h) (hm : Admissible δ M) (hs : Stretch (B^n) M)
    (hg : LatticeAction M) (hp : ∀ u ∈ p, Grid u ∧ 0 < altitude h u)
    (ht : 0 ≤ θ) (hb : 1 ≤ B) (hk : 2 ≤ K) (hk' : 2 * (k:ℝ) ≤ K)
    (hn : 0 < n) (hη : (k+1:ℝ)*η ≤ 1/2) (he : η ≤ 1) :
    ∑ v ∈ s, cost θ (h ᵥ* M) v ≤
      (∑ u ∈ p, cost θ h u) * Real.exp (bill k θ K B * n) := by
  rw [sum_mul]
  refine family_bound _ ((hh.image hm).cost_nonneg θ) (stepLink η h M) _ hc ?_
  intro u hu
  obtain ⟨hgu,hzu⟩ := hp u hu
  apply bill_sum ht hb (by linarith) hn hzu ((hg u).mpr hgu)
  intro v hv
  obtain ⟨hgv,t,h₁,h₂⟩ := (mem_filter.mp hv).2
  refine ⟨hgv,?_,?_⟩
  · apply (h₁.forward h₂ hs).trans
    apply (mul_le_of_le_one_right (by linarith [hs.one] : 0 ≤ B^n+1) he).trans
    linarith only [hs.one,mul_le_mul_of_nonneg_right hk hs.pos.le]
  · apply (h₁.ratio h₂ hh hm hs hg hgu hgv hη).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' hs.pos.le)
      ((hh.image hm).alt_nonneg v)

end PMix.Window
