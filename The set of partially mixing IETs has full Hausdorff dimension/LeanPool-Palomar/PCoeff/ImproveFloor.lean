module

public import PCoeff.HeightBonus

/-! # Recovering a fixed fraction of the remaining volume before the cutoff -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Speed
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k N : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {W l : List (Arrow (Fin k))} {x y : Fin k → ℝ} {M D K B m : ℝ}


theorem terminal (hr : r.Valid) (hW : Walk r W r) (K : ℝ) (hK : 1 ≤ K) :
    Lower r (NormalizedEvent r W) Finset.univ (fun p ↦ p = r) K := by
  obtain ⟨ε,hε,hg⟩ := bonus (W:=W) hr hW (reach_self _) K hK
  refine ⟨ε,hε,?_⟩
  filter_upwards [hg,eventually_ge_atTop (2^W.length*K)] with D hD hd M g S U p _ he x hx hL hb
  subst p
  obtain ⟨B,m,hm,hB,F,rfl⟩ := U
  have hs : raw W ⊆ visible r W B r x := by
    intro y hy
    refine ⟨[],.nil _,hy,fun i ↦ ?_⟩
    have h := final_bound (mul_nonneg (zero_le_one.trans hK) S.pos.le) hb W i
    change final W x i ≤ B
    rw [← mul_assoc] at h
    exact h.trans ((mul_le_mul_of_nonneg_right hd S.pos.le).trans hB)
  have h := hD B m M hm S.pos F _ hx hL hb
  rw [Set.union_eq_left.mpr hs] at h
  exact (le_div_iff₀ (sub_pos.mpr hm)).mpr h

def Improvement (r : Rows (Fin k)) (W : List (Arrow (Fin k))) (D ρ : ℝ) :=
  ∀ B m M, m < total k → 0 < M → D*M ≤ B → Floor r W B m (D*M) →
    Floor r W B (total k - ρ*(total k-m)) M

theorem improve_floor [NeZero k] (H : Arena r N) (hW : Walk r W r) :
    ∃ D ρ, 1 < D ∧ ρ ∈ Set.Ioo (0:ℝ) 1 ∧ Improvement r W D ρ := by
  obtain ⟨ε,hε,hh⟩ := uniform H (terminal H.valid hW)
  obtain ⟨D,hD,h⟩ := ((eventually_gt_atTop (1:ℝ)).and hh).exists
  refine ⟨D,1 - min ε (1/2),hD,⟨by linarith [min_le_right ε (1/2)],
    sub_lt_self _ (lt_min hε (by norm_num))⟩,?_⟩
  intro B m M hm hM hB F p hp x hx hX
  have he := (min_le_left ε (1/2)).trans
    (h _ _ (local_fraction hm hM F) ⟨B,m,hm,hB,F,rfl⟩ p hp x hx hX)
  unfold fraction at he
  linarith only [(le_div_iff₀ (sub_pos.mpr hm)).mp he]

end Speed

end PMix.Fixed
