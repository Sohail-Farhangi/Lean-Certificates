module
public import Glasner.Bridge

/-! Construct stages with a decreasing reserve of error. The modulus for
the existing map is chosen before asking for a new period. -/
@[expose] public section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation Filter Topology

structure Stage where
  m : ℕ
  ord : 2 ≤ m
  L : ℕ
  pos : 0 < L
  F : Spin → Spin
  cont : Continuous F

def start : Stage := ⟨4,by decide,1,by decide,id,continuous_id⟩

def sep : ℝ := dist (twist 4 1) 1

theorem sep_pos : 0 < sep := by
  apply dist_pos.mpr
  intro he
  have h : ch 1 (root 4) = 1 := by
    have hx := pixel_rotate 4 1 1 false
    rw [he,one_mul] at hx
    have hz : pixel 1 false = 1 := rfl
    rwa [hz,mul_one,eq_comm] at hx
  exact ch_one_ne (by simpa using root_nonzero (q := 4) (n := 1) (by decide) (by decide)) h

structure Next (A : Stage) (d : ℕ) (c η : ℝ) where
  B : Stage
  extend : A.L ≤ B.L
  S : Set ℤ
  bound : ∀ t ∈ S, |(t:ℝ)| ≤ B.L
  test : UniformTest d η S
  P : Spin → Spin
  base : ∀ z, B.F z = A.F (P z)
  old : ∀ t : ℤ, |(t:ℝ)| ≤ A.L → ∀ z,
    dist (B.F (twist B.m t * z)) (A.F (twist A.m t * P z)) ≤ c
  fresh : ∀ t ∈ S, ∀ z, dist (B.F (twist B.m t * z)) (A.F (twist A.m 1 * P z)) ≤ c

theorem advance (A : Stage) (d : ℕ) {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    Nonempty (Next A d c η) := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous A.cont) c hc
  obtain ⟨V⟩ := bridge A.pos A.ord d (half_pos hδ) hη
  let B : Stage := ⟨V.n,V.order,max A.L V.n,lt_of_lt_of_le A.pos (le_max_left _ _),
    A.F ∘ V.P,A.cont.comp V.cont⟩
  refine ⟨⟨B,le_max_left _ _,V.S,fun t ht => (V.bound t ht).trans ?_,V.test,V.P,
    fun _ => rfl,fun t ht z => (hu ((V.old t ht z).trans_lt (half_lt_self hδ))).le,
    fun t ht z => (hu ((V.fresh t ht z).trans_lt (half_lt_self hδ))).le⟩⟩
  exact_mod_cast (le_max_right A.L V.n)

structure Ladder where
  r : ℕ → ℝ
  pos : ∀ k, 0 < r k
  dec : StrictAnti r
  small : Tendsto r atTop (𝓝 0)
  init : r 0 = sep/2
  A : ℕ → Stage
  base : A 0 = start
  E : ∀ k, Next (A k) (k+1) (r k - r (k+1)) (r k)
  step : ∀ k, A (k+1) = (E k).B

theorem ladder : Nonempty Ladder := by
  let r (k : ℕ) := sep/2 * (1/2:ℝ)^k
  have hp (k : ℕ) : 0 < r k := by have := sep_pos; unfold r; positivity
  have hm : StrictAnti r := strictAnti_nat_of_succ_lt fun k => by
    have : r (k+1) = r k*(1/2) := by unfold r; rw [pow_succ,mul_assoc]
    rw [this]
    linarith [hp k]
  have hs : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (sep/2)
  let L (k : ℕ) (B : Stage) := Classical.choice
    (advance B (k+1) (sub_pos.mpr (hm (Nat.lt_succ_self k))) (hp k))
  let A : ℕ → Stage := Nat.rec start fun k B => (L k B).B
  exact ⟨r,hp,hm,hs,by simp [r],A,rfl,fun k => L k (A k),fun _ => rfl⟩

end Katznelson.Glasner
end
