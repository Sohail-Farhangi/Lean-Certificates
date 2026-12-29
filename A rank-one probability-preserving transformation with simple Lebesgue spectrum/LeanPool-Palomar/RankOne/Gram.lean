module

public import RankOne.Link
public import RankOne.Dense

/-!
# Equality of the Gram matrices

For a fixed pair of translates there is eventually room in the tower
for every level appearing in their expansions. Use Link.gram at that
stage and pass to the limit. A common shift treats arbitrary integer
indices without a boundary term.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

namespace Recipe.Realization
variable {R : Recipe} (S : R.Realization)

lemma link_base {s n : ℕ} (h : s ≤ n) :
    S.Link n (R.h n) (S.vec s) (R.Q s n) := by
  induction n,h using Nat.le_induction with
  | base =>
    simpa using (Link.atom (S:=S) (n:=s) 0 (R.hpos s))
  | succ n h ih =>
    rw [R.Q_next h]
    exact ih.refine le_rfl (by intro j; have := R.pad n j; omega)

lemma link_inside {s n : ℕ} (h : s < n) :
    S.Link n (R.h n - (n+1)) (S.vec s) (R.Q s n) := by
  cases n with
  | zero => omega
  | succ n =>
    have hs : s ≤ n := by omega
    rw [R.Q_next hs]
    exact (S.link_base hs).refine le_rfl (by intro j; have := R.pad n j; omega)

/-- Once the top margin contains k+1 levels, no boundary error remains. -/
lemma link_shift {s n k : ℕ} (hs : s < n) (hk : k ≤ n) :
    S.Link n (R.h n) (S.U k (S.delta s)) (char k * R.W s n) := by
  have h := S.link_inside hs
  have hh := R.height n
  have a := h.translated (t:=R.h n) k (by omega)
  have b := h.translated (t:=R.h n) (k+1) (by omega)
  rw [Nat.cast_succ,char_add,S.U_add] at b
  rw [delta,map_sub,Recipe.W,diff,coord,sub_mul,one_mul,mul_sub,← mul_assoc]
  exact a.sub b

lemma gram_natural (s t i j : ℕ) :
    ⟪S.U i (S.delta s),S.U j (S.delta t)⟫_ℂ =
    ⟪mode i (R.target s),mode j (R.target t)⟫_ℂ := by
  have h : Tendsto (fun n ↦ pair (char i * R.W s n) (char j * R.W t n))
      atTop (𝓝 ⟪S.U i (S.delta s),S.U j (S.delta t)⟫_ℂ) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop s,eventually_gt_atTop t,
      eventually_ge_atTop i,eventually_ge_atTop j] with n hs ht hi hj
    exact (S.link_shift hs hi).gram (S.link_shift ht hj)
  exact tendsto_nhds_unique h (R.target_pair s t i j)

/-- Shift both indices together to bring them into the tower. -/
theorem gram (s t : ℕ) (i j : ℤ) :
    ⟪S.family s i,S.family t j⟫_ℂ =
    ⟪mode i (R.target s),mode j (R.target t)⟫_ℂ := by
  change ⟪S.U i (S.delta s),S.U j (S.delta t)⟫_ℂ = _
  let k := max (-i) (-j)
  rw [← (S.U k).inner_map_map,← (mode k).inner_map_map,
    ← S.U_add,← S.U_add,← mode_add,← mode_add]
  have h := S.gram_natural s t (k+i).toNat (k+j).toNat
  rwa [Int.toNat_of_nonneg (by unfold k; omega : 0 ≤ k+i),
    Int.toNat_of_nonneg (by unfold k; omega : 0 ≤ k+j)] at h

end Recipe.Realization
end RankOne
