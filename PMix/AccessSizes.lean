module

public import PMix.AccessFactor

/-! # Uniform constants for the isolation estimate -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation

structure Sizes (D : Settings U.family.A) (δ ε : ℝ) where
  d : ℕ
  L : ℝ
  a : ℝ
  k : ℝ
  length : 0 < L
  room : 16*L ≤ δ
  mesh : 0 < a
  short : 2*a ≤ L
  pos : 0 < k
  window : ((2:ℝ)⁻¹)^d * (2*D.B+1) ≤ L
  shift : 4*a ≤ (D.B⁻¹)^d*(ε*δ)
  payoff : 2*k ≤ (D.B⁻¹)^d*(ε*δ)

theorem sizes {ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : Nonempty (Sizes D δ ε) := by
  let L := δ/16
  have hl : 0 < L := by unfold L; positivity
  have hb : 0 < D.B := zero_lt_two.trans_le D.two
  have ht : Tendsto (fun j : ℕ ↦ ((2:ℝ)⁻¹)^j * (2*D.B+1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹)
      (by positivity) (by norm_num)).mul_const (2*D.B+1)
  obtain ⟨d,hd⟩ := (ht.eventually (gt_mem_nhds hl)).exists
  let k := (D.B⁻¹)^d*(ε*δ)/4
  have hk : 0 < k := by unfold k; positivity
  refine ⟨d,L,min (L/2) k,k,hl,by unfold L; linarith,
    lt_min (half_pos hl) hk,?_,hk,hd.le,?_,?_⟩
  · linarith [min_le_left (L/2) k]
  · have := min_le_right (L/2) k
    unfold k at *
    linarith
  unfold k at *
  linarith

end Path
end PMix.Reversal.Atlas
