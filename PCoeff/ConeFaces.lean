module

public import PCoeff.GateCount
public import PCoeff.StripVolume

/-! # Thin inner boundary of each induction cone -/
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

variable {A J v w : List (Arrow (Fin k))} {ρ : ℝ}

open Radial Radial.Upper Metric
variable {b t : ℝ}


def face (l : List (Arrow (Fin k))) (i : Fin k) : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (Matrix.toLin' (product ℝ l)⁻¹)

theorem raw_iff (h : Walk p l q) :
    x ∈ raw l ↔ ∀ i, 0 < face l i x := by
  let A := product ℝ l
  have hu : IsUnit A.det := by unfold A; rw [h.det_product]; exact isUnit_one
  change x ∈ raw l ↔ ∀ i, 0 < (A⁻¹ *ᵥ x) i
  constructor
  · rintro ⟨y,hy,rfl⟩
    change ∀ i, 0 < (A⁻¹ *ᵥ (A *ᵥ y)) i
    rw [mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec]
    exact hy
  intro hz
  refine ⟨A⁻¹ *ᵥ x,hz,?_⟩
  change A *ᵥ (A⁻¹ *ᵥ x) = x
  rw [mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec]

theorem cap_norm (hx : x ∈ cap 1) : ‖x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  obtain ⟨hp,hs⟩ := (cap_one x).mp hx
  intro i
  rw [Real.norm_eq_abs,abs_of_pos (hp i)]
  exact (Finset.single_le_sum (fun j _ ↦ (hp j).le) (mem_univ i)).trans hs

def edge (l : List (Arrow (Fin k))) (b : ℝ) := ⋃ i, strip (face l i) b

theorem edge_mem (h : Walk p l q) (hx : x ∈ piece l) (hy : y ∉ raw l)
    (hd : ‖x-y‖ ≤ b) : x ∈ edge l b := by
  rw [raw_iff h] at hy
  push Not at hy
  obtain ⟨i,hi⟩ := hy
  refine mem_iUnion.mpr ⟨i,cap_norm hx.1,(raw_iff h).mp hx.2 i,x-y,hd,?_⟩
  rw [map_sub]
  linarith only [hi]

theorem edge_bound (l : List (Arrow (Fin k))) (hb : 0 < b) :
    volume.real (edge l b) ≤ k*(4^k*b) := by
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ strip_le (face l i) hb

theorem edge_sub (l : List (Arrow (Fin k))) (b : ℝ) :
    edge l b ⊆ closedBall 0 1 := by
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  rw [mem_closedBall,dist_zero_right]
  exact hi.1

end Speed

end PMix.Fixed
