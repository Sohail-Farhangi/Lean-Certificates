module

public import PMix.SlideBounds
public import PMix.SlideStep

/-! # Iterated contraction of label probabilities along limiting paths -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)

variable {ε : ℝ}

theorem weight_bound (he : ε ≤ 1) (he' : ε ≤ D.B⁻¹ * δ) (j N : ℕ)
    {ν σ : Measure (P.rows A j).Points} [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    (hv : (P.rows A j).Invariant ν) (hs : (P.rows A j).Invariant σ) :
    Gap ((P.rows A j).weights ν) ((P.rows A j).weights σ) ((1-ε)^N) := by
  induction N generalizing j with
  | zero =>
    rw [pow_zero]
    exact (P.rows A j).weight_gap_one
  | succ N ih =>
    let t := (P.pt j).val.2.2
    let c := (P.pt j).val.2.1
    have F := A.returns (P.edge j)
    have hm : product ℝ (U.path [t]) = U.family.A t := by
      rw [U.path_matrix]
      simp [multiply]
    have h := P.edge j
    have hx : Widths (U.path [t]) (P.pt j).val.1.1 (c • (P.pt (j+1)).val.1.1) :=
      (U.path_walk [t]).width_iff.mpr ⟨fun i ↦ mul_pos F.pos
        ((A.layout (P.pt (j+1))).pos i),by rw [hm]; exact h.1⟩
    have hr : c⁻¹ • (P.pt (j+1)).val.1.2 =
        (P.pt j).val.1.2 ᵥ* product ℝ (U.path [t]) := by
      rw [hm,h.2,inv_smul_smul₀ F.pos.ne']
    rw [pow_succ']
    exact F.contract (P.rows A j) (P.rows A (j+1)) (U.path_walk [t]) hx hr
      (Admitted.entry U t) (A.bounds (P.pt (j+1))).1.2.2 he
      (fun i ↦ he'.trans (A.common (P.pt j) i)) (pow_nonneg (sub_nonneg.mpr he) N)
      hv hs (ih (j+1) (F.transport _ _ hv) (F.transport _ _ hs))

end Path
end PMix.Reversal.Atlas
