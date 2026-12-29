module

public import RankOne.Bases

/-!
# Identify levels with characters at a finite stage

The relation Link keeps a record of the allowed interval of frequencies.
It is stable under linear combinations, simultaneous translation and
refinement. On the first h levels the correspondence preserves inner
products exactly.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

namespace Recipe.Realization
variable {R : Recipe} (S : R.Realization)

/-- The linear relation sending the i-th normalized level to the i-th
character. Only the first b levels may occur. Keeping the bound explicit
lets us handle both refinement and translation. -/
inductive Link (n b : ℕ) : Hilb S.μ → Wave → Prop where
  | atom (i : ℕ) (hi : i < b) : Link n b (S.U i (S.vec n)) (char i)
  | zero : Link n b 0 0
  | add {v w F G} : Link n b v F → Link n b w G → Link n b (v+w) (F+G)
  | smul (c : ℂ) {v F} : Link n b v F → Link n b (c • v) (c • F)

namespace Link

variable {S : R.Realization} {n b t : ℕ} {v w : Hilb S.μ} {F G : Wave}

lemma band (h : S.Link n b v F) : Band b F := by
  induction h with
  | atom i hi => exact Band.atom _ hi
  | zero => exact Band.zero
  | add _ _ a b => exact a.add b
  | smul c _ a => exact a.smul c

lemma sub (h : S.Link n b v F) (g : S.Link n b w G) :
    S.Link n b (v-w) (F-G) := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))

lemma sum {ι : Type} {s : Finset ι} {a : ι → Hilb S.μ} {p : ι → Wave}
    (h : ∀ i ∈ s, S.Link n b (a i) (p i)) :
    S.Link n b (∑ i ∈ s, a i) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (by simp [hj]))

lemma translated (h : S.Link n b v F) (k : ℕ) (hk : k+b ≤ t) :
    S.Link n t (S.U k v) (char k*F) := by
  induction h with
  | atom i hi =>
    rw [← S.U_add,← char_add,← Nat.cast_add]
    exact atom _ (by omega)
  | zero => rw [map_zero,mul_zero]; exact zero
  | add _ _ a b => rw [map_add,mul_add]; exact a.add b
  | smul c _ a => rw [map_smul,mul_smul_comm]; exact a.smul c

lemma refine (h : S.Link n b v F) (hb : b ≤ R.h n)
    (ht : ∀ j, R.base n j + R.h n ≤ t) :
    S.Link (n+1) t v (R.P n * F) := by
  induction h with
  | atom i hi =>
    rw [S.vec_next,Recipe.P,map_smul,map_sum,smul_mul_assoc,Finset.sum_mul]
    apply smul
    apply sum
    intro j _
    rw [← S.U_add,← char_add,add_comm (i:ℤ),← Nat.cast_add]
    exact atom _ (by have := ht j; omega)
  | zero => rw [mul_zero]; exact zero
  | add _ _ a b => rw [mul_add]; exact a.add b
  | smul c _ a => rw [mul_smul_comm]; exact a.smul c

lemma test_atom (g : S.Link n (R.h n) w G) (i : ℕ) (hi : i < R.h n) :
    ⟪S.U i (S.vec n),w⟫_ℂ = pair (char i) G := by
  induction g with
  | atom j hj => rw [S.levels_inner n i j hi hj,pair_char]; simp
  | zero => simp [pair]
  | add a b ha hb =>
    rw [inner_add_right,pair_add_right (char_cont _) a.band.cont b.band.cont,ha,hb]
  | smul c _ a => rw [inner_smul_right,pair_smul_right,a]

lemma gram (h : S.Link n (R.h n) v F) (g : S.Link n (R.h n) w G) :
    ⟪v,w⟫_ℂ = pair F G := by
  induction h with
  | atom i hi => exact g.test_atom i hi
  | zero => simp [pair]
  | add a b ha hb =>
    rw [inner_add_left,pair_add_left a.band.cont b.band.cont g.band.cont,ha,hb]
  | smul c _ a => rw [inner_smul_left,pair_smul_left,a]

end Link

end Recipe.Realization
end RankOne
