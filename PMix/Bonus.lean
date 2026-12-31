module

public import PMix.Raw

/-! # The lower envelope of successful cone volumes

Subtracting a common lower bound preserves the splitting inequality.
On balanced heights there is a quantitative gain, proved by following
one prescribed finite path. The opposite branch retains the entire
common lower bound. This point is needed to upgrade a positive measure
statement to a full measure statement.
-/
@[expose] public section
noncomputable section
open Matrix Finset MeasureTheory Set
open scoped Matrix ENNReal
namespace PMix.Rauzy

variable {k : ℕ} {x y : Fin k → ℝ}
  {p q r : Rows (Fin k)} {e f : Arrow (Fin k)} {l W : List (Arrow (Fin k))}
  {m : ℝ}

def FloorAt (r : Rows (Fin k)) (W : List (Arrow (Fin k))) (m : ℝ) :=
  ∀ p, Reach r p → ∀ x, Tall x → m ≤ weight x (seen r W p)

theorem Tall.less_floor (hx : Tall x) (hw : f.winner = e.loser)
    (hl : f.loser = e.winner) {u v w : ℝ}
    (h : odds e.winner e.loser x * u + odds f.winner f.loser x * v ≤ w) :
    odds e.winner e.loser x * (u - m) + odds f.winner f.loser x * (v - m) ≤ w - m := by
  rw [hw,hl] at h ⊢
  rw [mul_sub,mul_sub,sub_add_sub_comm,← add_mul,hx.odds_add,one_mul]
  exact sub_le_sub h le_rfl

theorem FloorAt.score (hm : FloorAt r W m) :
    Score r (fun p x ↦ weight x (seen r W p) - m) where
  nonneg _ hp _ hx := sub_nonneg.mpr (hm _ hp _ hx)
  split _ he hf hw hl _ hx :=
    hx.less_floor hw hl (he.split_weight hf hw hl hx he.seen_pulls hf.seen_pulls)

theorem weight_covered (hx : Tall x) {s : Set (Fin k → ℝ)} (h : raw [] ⊆ s) :
    weight x s = volume.real (cap (1 : Fin k → ℝ)) := by
  rw [← hx.weight_total,weight,weight,inter_univ]
  rw [Set.inter_eq_left.mpr (show cap x ⊆ s from fun y hy ↦ h ((raw_nil y).mpr hy.1))]

theorem FloorAt.bonus (hm : FloorAt r W m) (hr : r.Valid)
    (hlt : m < volume.real (cap (1 : Fin k → ℝ))) (h : Walk p l q) (hp : Reach r p)
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, Tall x → ∀ M : ℝ, 0 < M →
      Large Finset.univ x M → (∀ i, x i ≤ K*M) →
      ε ≤ weight x (seen r W p ∪ raw l) - m := by
  induction h generalizing K with
  | nil =>
    refine ⟨_,sub_pos.mpr hlt,?_⟩
    intro x hx _ _ _ _
    exact le_of_eq (by rw [weight_covered hx Set.subset_union_right])
  | @cons p t q e l he _ ih =>
    have hK' := zero_lt_one.trans_le hK
    obtain ⟨δ,hδ,hg⟩ := ih (hp.step he) (2*K) (by linarith)
    refine ⟨(2*K)⁻¹ * δ,by positivity,?_⟩
    intro x hx M hM hL hb
    obtain ⟨f,s,hf,hw,hl⟩ := he.ends.swap.move (hp.valid hr) he.1.symm
    have hδ' := hg _ (hx.after_gain e.winner e.loser) M hM
      (hL.gain hx _ _) (fun i ↦ by
        rw [mul_assoc]
        exact gain_bound hb _ _ _ (mul_pos hK' hM).le)
    have h0 := sub_nonneg.mpr (hm _ (hp.step hf) _ (hx.after_gain f.winner f.loser))
    have h' : Pulls f (seen r W s) (seen r W p ∪ raw (e::l)) :=
      fun _ h hp ↦ Or.inl (hf.seen_pulls _ h hp)
    have hsplit := he.split_weight hf hw hl hx (he.seen_or_pulls (l := l)) h'
    exact (mul_le_mul (hx.odds_lower hK' hb _ (hL e.loser (mem_univ _))) hδ'
      hδ.le (hx.odds_pos _ _).le).trans ((le_add_of_nonneg_right
        (mul_nonneg (hx.odds_pos _ _).le h0)).trans (hx.less_floor hw hl hsplit))

theorem FloorAt.base (hm : FloorAt r W m) (hr : r.Valid)
    (hlt : m < volume.real (cap (1 : Fin k → ℝ))) (h : Walk r W r) :
    ∀ K : ℝ, 1 ≤ K → LowerAt r (fun p x ↦ weight x (seen r W p) - m)
      Finset.univ (fun p ↦ p = r) K := by
  intro K hK
  obtain ⟨ε,hε,hg⟩ := hm.bonus hr hlt h (reach_self _) K hK
  rw [Set.union_eq_left.mpr (raw_subset_seen r W)] at hg
  exact ⟨ε,hε,by rintro _ _ rfl; exact hg⟩

end PMix.Rauzy
