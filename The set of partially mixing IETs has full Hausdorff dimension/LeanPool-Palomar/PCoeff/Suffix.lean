module

public import PCoeff.SignedOrder

/-! # Overlapping past cylinders must be suffix-related -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


theorem snoc (h : Walk p (l ++ [e]) r) : ∃ q, Walk p l q ∧ Step q e r := by
  obtain ⟨q,hq,ht⟩ := reverse_split h
  cases ht with
  | cons he hh =>
    cases hh
    exact ⟨q,hq,he⟩

theorem past_drop (hx : x ∈ past p (l++[e])) : e.matrix ℝ *ᵥ x ∈ past p l := by
  change product ℝ (l++[e]) *ᵥ x ∈ interior (cone p) at hx
  rw [product_append,← mulVec_mulVec] at hx
  simpa only [past,mem_ofPred_eq,product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one] using hx

theorem suffix [NeZero k] (g : Walk p l r) (h : Walk q v r) (hp : p.Valid) (hq : q.Valid)
    (hx : x ∈ past p l) (hy : x ∈ past q v) (hl : l.length ≤ v.length) :
    ∃ t, v = t ++ l ∧ Walk q t p := by
  induction l using List.reverseRecOn generalizing v x r with
  | nil =>
    cases g
    exact ⟨v,(List.append_nil _).symm,h⟩
  | append_singleton l e ih =>
    induction v using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton v f _ =>
      obtain ⟨a,ha,he⟩ := snoc g
      obtain ⟨b,hb,hf⟩ := snoc h
      obtain ⟨rfl,rfl⟩ := past_unique he hf (ha.valid hp) (hb.valid hq)
        (past_last ha hp hx) (past_last hb hq hy)
      obtain ⟨t,ht,hw⟩ := ih ha hb (past_drop hx) (past_drop hy) (by simpa using hl)
      exact ⟨t,by rw [ht,List.append_assoc],hw⟩

end Suspend

end PMix.Fixed
