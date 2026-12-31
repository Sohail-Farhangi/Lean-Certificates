module

public import PCoeff.MixedLaw

/-! # A choice of checkpoint scale, aperture and uniform costs -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge PMix.Tree
open scoped Matrix
namespace PMix.Window.Mixed

variable {k : ℕ} {ι : Type*} [Fintype ι]

structure Harness (P : Trials ι) (A : ι → Square k) (δ : ℝ) where
  m : ℕ
  θ : ℝ
  q : ℝ
  B : ℝ
  K : ℝ
  η : ℝ
  rich : PMix.Lineage.Growth A δ
  grid : ∀ i, LatticeAction (A i)
  bounds : ∀ i, Stretch B (A i)
  block : 0 < m
  theta : 0 < θ
  decay : 0 < q
  base : 2 ≤ B
  floor : 2 ≤ K
  factor : 2 * (k:ℝ) ≤ K
  radius : 0 < η
  small : η ≤ 1/2
  pull : (k+1:ℝ)*η ≤ 1/2
  exact_step : (B^m+1)*η < 1
  free : FreeStep P A δ m θ q

variable {P : Trials ι} {A : ι → Square k} {δ : ℝ}

theorem choose_frame (h : PMix.Lineage.Growth A δ) (hg : ∀ i, LatticeAction (A i)) (P : Trials ι)
    (step : Contract P A δ) (L ε : ℝ) (he : 0 < ε) :
    ∃ Q : Harness P A δ, L ≤ Q.K ∧ Q.η ≤ ε := by
  obtain ⟨m,t,q,hm,ht,hq,hf⟩ := step
  obtain ⟨B,hb,hs⟩ := stretch_exists h.adm
  let K := max 2 (max (2*(k:ℝ)) L)
  have hb' : 0 < B := by linarith
  have hs' : 0 < B^m+1 := by positivity
  have hk' : 0 < (k:ℝ)+1 := by positivity
  obtain ⟨r,hr,hu⟩ := exists_between (lt_min he (lt_min (by norm_num : (0:ℝ)<1/2)
    (lt_min (div_pos (by norm_num : (0:ℝ) < 1/2) hk') (div_pos one_pos hs'))))
  simp only [lt_min_iff] at hu
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hu
  refine ⟨⟨m,t,q,B,K,r,h,hg,hs,hm,ht,hq,hb,le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _),hr,h₂.le,?_,?_,hf⟩,?_,h₁.le⟩
  · rw [mul_comm]
    exact ((lt_div_iff₀ hk').mp h₃).le
  · rw [mul_comm]
    exact (lt_div_iff₀ hs').mp h₄
  · exact (le_max_right _ _).trans (le_max_right _ _)

namespace Harness

variable (Q : Harness P A δ)

theorem base_one : 1 ≤ Q.B := le_trans (by norm_num) Q.base
theorem K_one : 1 ≤ Q.K := le_trans (by norm_num) Q.floor

def C : ℝ := bill k Q.θ Q.K Q.B * Q.m

theorem C_nonneg : 0 ≤ Q.C :=
  mul_nonneg (bill_nonneg k Q.theta.le Q.K_one Q.base_one) (Nat.cast_nonneg _)

include Q in
theorem adm (w : List ι) : Admissible δ (multiply A w) := Admissible.words Q.rich.adm w
theorem stretch (w : List ι) : Stretch (Q.B^w.length) (multiply A w) :=
  Stretch.words Q.rich.adm Q.bounds _

include Q in
theorem lattice (w : List ι) : LatticeAction (multiply A w) := LatticeAction.words Q.grid _

def Seed (h : Row k) (S : Set ℝ) (r : ℕ) : Prop :=
  Direction δ h ∧ (∀ t ∈ S, ‖t • h‖ + 1 ≤ Q.K) ∧
  ∀ (w : List ι), r ≤ w.length → ∀ t ∈ S, ∀ z, Grid z →
    close Q.η t (h ᵥ* multiply A w) z →
    1 ≤ Q.K * Q.B^w.length * altitude (h ᵥ* multiply A w) z

end Harness
end PMix.Window.Mixed
