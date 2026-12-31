module

public import PCoeff.LineageRecurrent
public import PCoeff.FabricContract
public import PMix.SlideDecay
public import PMix.SlideUnique

/-! # Vanishing differences of weights and layers -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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
    let t := (P.pt j).val.2.2.1
    let c := (P.pt j).val.2.1
    have F := A.returns (P.edge j)
    have hm : product ℝ (U.path [t]) = U.mat t := by
      rw [U.path_matrix]
      simp [multiply]
    have h := P.edge j
    have hx : Widths (U.path [t]) (P.pt j).val.1.1 (c • (P.pt (j+1)).val.1.1) :=
      (U.path_walk [t]).width_iff.mpr ⟨fun i ↦ mul_pos F.pos
        ((A.Frame (P.pt (j+1))).pos i),by rw [hm]; exact h.1⟩
    have hr : c⁻¹ • (P.pt (j+1)).val.1.2 =
        (P.pt j).val.1.2 ᵥ* product ℝ (U.path [t]) := by
      rw [hm,h.2.1,inv_smul_smul₀ F.pos.ne']
    rw [pow_succ']
    exact F.contract (P.rows A j) (P.rows A (j+1)) (U.path_walk [t]) hx (by simpa only [rows,A.roof] using hr)
      (Admitted.entry U t) (by rw [rows,A.roof]; exact (A.bounds (P.pt (j+1))).1.2.2) he
      (fun i ↦ by rw [rows,A.roof]; exact he'.trans (A.common (P.pt j) i)) (pow_nonneg (sub_nonneg.mpr he) N)
      hv hs (ih (j+1) (F.transport _ _ hv) (F.transport _ _ hs))

end Path
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)


variable {j : ℕ} {ν σ : Measure (P.rows A j).Points}
  [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]

theorem weight_le (hv : (P.rows A j).Invariant ν) (hs : (P.rows A j).Invariant σ)
    (i : Fin (n+2)) : (P.rows A j).weights ν i ≤ (P.rows A j).weights σ i := by
  let ε := min 1 (D.B⁻¹*δ)
  have he : 0 < ε := lt_min zero_lt_one (mul_pos (inv_pos.mpr
    (D.stretch (P.pt 0).val.2.2.1).pos) A.reg.rich.pos)
  have hu : ε ≤ 1 := min_le_left _ _
  apply sub_nonpos.mp
  refine ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr hu) (sub_lt_self (1:ℝ) he)) (Eventually.of_forall fun N ↦ ?_)
  simpa only [Finset.sum_singleton] using
    P.weight_bound A hu (min_le_right _ _) j N hv hs {i}

theorem layer_eq (hv : (P.rows A j).Invariant ν) (hs : (P.rows A j).Invariant σ)
    {E : Set (P.rows A j).Points} (hm : MeasurableSet E) (he : (P.rows A j).Layer E) :
    ν E = σ E := by
  have heq : (P.rows A j).weights ν = (P.rows A j).weights σ :=
    funext fun i ↦ le_antisymm (P.weight_le A hv hs i) (P.weight_le A hs hv i)
  have hm' : ν.real E = σ.real E := by
    rw [(P.rows A j).layer_mass hv hm he,(P.rows A j).layer_mass hs hm he,heq]
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    congrArg ENNReal.ofReal hm'

end Path
end PMix.Lineage.Atlas
end
