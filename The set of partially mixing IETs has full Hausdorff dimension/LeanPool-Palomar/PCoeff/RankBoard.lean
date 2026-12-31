module

public import PCoeff.RankFind
public import PCoeff.RankDeficit
public import PCoeff.RankCost

/-! # Finite model of the empirical-branch dynamics -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge.Rank
variable {P Q : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}

variable {δ : Fin n → ℝ} {G : Fin n → Set ℝ} {B L : ℝ}


structure Board (p : Rows (Fin k)) (x f : Fin k → ℝ) (n : ℕ) (d : ℝ) where
  perm : Equiv.Perm (Fin n)
  drop : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ drop i
  total : ∑ i, drop i = d
  basePt : Fin n → ℝ
  record : Fin n → ℝ
  complete : ∀ a, Function.Injective (fun l : ℕ ↦ (p.iet x)^[l] a) →
    ∃ j, rank (p.iet x) n a a = record j
  step : ∀ j, ∃ i, record j ∈ piece p.top f i ∧
    record (perm j) = record j + p.jump f i ∧
    basePt (perm j) - drop j = basePt j + p.jump x i

theorem board (hp : p.Valid) (hx : ∀ i, 0 < x i) (hd : 0 < d)
    (h : Run p x f n d a) (hi : Function.Injective (fun l : ℕ ↦ (p.iet x)^[l] a)) :
    Nonempty (Board p x f n d) := by
  have ht := h.endpt
  cases n with
  | zero => rw [Function.iterate_zero_apply] at ht; linarith
  | succ n =>
    let T := p.iet x
    let W := sample T (n+1) a
    have hu := sample_inj (next_inj hi) (n+1)
    obtain ⟨σ,hσ⟩ := sorted (sample T (n+1) (T a)) W
    have hq := rank_equiv hσ hu (sample_inj hi _)
    rw [sample_next] at hσ hu hq
    obtain ⟨U,hf,hl,rfl⟩ := h
    have hs : March T W d := deck_march hf hl
    refine ⟨⟨σ,(fun i ↦ W (σ i) - T (W i)),(fun i ↦ sub_nonneg.mpr
      (aligned_le hs hd.le hu hσ i)),deficit ht σ,W,(fun i ↦ rank T (n+1) a (W i)),
      (fun _ hb ↦ find_start hb hi (by omega)),?_⟩⟩
    intro j
    let i := names U hl j
    have hy : W j ∈ piece p.top x i := deck_names hf hl j
    have hv := inside hp hx hf (l:=j.val) (by rw [hl]; exact j.isLt) hy
    rw [hl] at hv
    refine ⟨i,hv,?_,?_⟩
    · have he := chart_jump hp hx hf hy
      rw [hl] at he
      have heq : T (W j) = W j + p.jump x i := hp.iet_apply hx hy
      rw [← heq] at he
      exact (hq j).symm.trans he
    rw [sub_sub_cancel]
    exact hp.iet_apply hx hy

end RankBand

end PMix.Fixed
