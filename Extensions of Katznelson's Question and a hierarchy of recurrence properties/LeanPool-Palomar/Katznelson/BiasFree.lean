module
public import Katznelson.BiasCollide

/-! Both exceptional events are strictly smaller than half of the same sample space. This supplies the random generators simultaneously. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype G]
  [Fintype I] [DecidableEq I]

theorem relation_mass {L : ℕ} (hs : L < p)
    (A : Finset (Samples I p G)) (h : ∀ a ∈ A, ¬Free (fst a) L) :
    A.card * p ≤ (2*Fintype.card I+1)^L * Fintype.card (Samples I p G) := by
  classical
  let U (w : Fin L → Symbol I) := univ.filter (fun a : Samples I p G =>
    read w ≠ 0 ∧ length (read w) ≤ L ∧ span (read w) (fst a) = 0)
  have cover (a : Samples I p G) (ha : a ∈ A) : ∃ w, a ∈ U w := by
    have hb := h a ha
    unfold Free at hb
    push Not at hb
    obtain ⟨v,hv,hc,hn⟩ := hb
    obtain ⟨w,rfl⟩ := short_word hv
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,hn,hv,hc⟩⟩
  have hsize (w) : (U w).card * p ≤ Fintype.card (Samples I p G) := by
    by_cases hn : (U w).Nonempty
    · obtain ⟨a,ha⟩ := hn
      obtain ⟨_,hv,hl,_⟩ := mem_filter.mp ha
      exact one_relation hv (hl.trans_lt hs) _ (fun _ hz => (mem_filter.mp hz).2.2.2)
    simp [not_nonempty_iff_eq_empty.mp hn]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Symbol,
    Fintype.card_prod,Fintype.card_bool] using covering A U _ _ cover hsize

theorem minority {c p Q R : ℕ} (hr : 0 < R) (hs : 2*Q < p)
    (he : c*p ≤ Q*R) : 2*c < R := by
  apply lt_of_mul_lt_mul_right (a:=p) _ (Nat.zero_le _)
  calc
    2*c*p = 2*(c*p) := by ring
    _ ≤ 2*(Q*R) := Nat.mul_le_mul_left _ he
    _ = 2*Q*R := by ring
    _ < R*p := by rw [mul_comm R]; exact Nat.mul_lt_mul_of_pos_right hs hr

theorem fresh [Nonempty I] (L k t : ℕ) (ht : 0 < t) (hs : L < p)
    (small : 2*(2*Fintype.card I+1)^L < p)
    (large : 2*(Fintype.card (ZMod p × G)*(t*k)^(2*k)) < (Fintype.card I)^k) :
    ∃ a : Samples I p G, Free (fst a) L ∧ Bias a (1/(t:ℝ)) := by
  classical
  let A := univ.filter (fun a : Samples I p G => ¬Free (fst a) L)
  let B := univ.filter (fun a : Samples I p G => ¬Bias a (1/(t:ℝ)))
  have ha := minority Fintype.card_pos small (relation_mass hs A (fun _ h => (mem_filter.mp h).2))
  have hb := minority Fintype.card_pos large (bias_mass k t ht B (fun _ h => (mem_filter.mp h).2))
  by_contra! h
  have hu : univ ⊆ A ∪ B := by
    intro a _
    by_cases hh : Free (fst a) L
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h a hh⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have he := (card_le_card hu).trans (card_union_le A B)
  rw [card_univ] at he
  change 2*B.card < Fintype.card (Samples I p G) at hb
  omega

end Katznelson.Channels
end
