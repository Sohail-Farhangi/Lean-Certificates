module

public import PCoeff.LineageSizes
public import PMix.HistoryCell
public import PMix.HistoryStates

/-! # Compact limiting records with full bilateral return names -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} (U : Atlas n) (ω : ℕ → Fin U.m) {δ : ℝ} {D : Settings U.mat}

abbrev Cell (U : Atlas n) := (Row (n+2) × Row (n+2)) × (ℝ × Fin U.m × (ℤ → Fin U.m))

def cell (b : ℕ) : U.Cell :=
  ((U.wAt ω b,U.rAt ω b),(U.shrinkAt ω b 1,ω b,fun i ↦ ω ((b:ℤ)+i).toNat))

def box (U : Atlas n) (δ B : ℝ) : Set U.Cell :=
  (Icc 0 (fun _ ↦ δ⁻¹) ×ˢ Icc 0 1) ×ˢ (Icc B⁻¹ 2⁻¹ ×ˢ univ)

theorem box_compact (δ B : ℝ) : IsCompact (U.box δ B) :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_univ)

theorem in_box (reg : Fit D δ U.initialHeight ω) (b : ℕ) :
    U.cell ω b ∈ U.box δ D.B := by
  have ht : 0 < U.scaleAt ω b := (reg.at_height b).pos
  have hw (i) : 0 ≤ U.wAt ω b i :=
    mul_nonneg ht.le ((U.stage ω b).positive i).le
  have hs : total (U.wAt ω b) ≤ δ⁻¹ := by
    rw [wAt,total_smul]
    exact (U.size_mem ω reg b).2
  have hh := (reg.at_height b).nonneg
  refine ⟨⟨⟨hw,fun i ↦ ?_⟩,⟨fun i ↦ ?_,fun i ↦ ?_⟩⟩,⟨?_,mem_univ _⟩⟩
  · exact (Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ i)).trans hs
  · exact mul_nonneg (inv_pos.mpr ht).le (hh i)
  · change (U.scaleAt ω b)⁻¹ * U.roofAt ω b i ≤ 1
    rw [inv_mul_le_iff₀ ht,mul_one]
    exact Finset.single_le_sum (fun j _ ↦ hh j) (Finset.mem_univ i)
  simpa only [pow_one,cell] using U.shrink_bounds ω reg b 1

end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} (U : Atlas n) (ω : ℕ → Fin U.m) {δ : ℝ} {D : Settings U.mat}

def states (U : Atlas n) (ω : ℕ → Fin U.m) := {u | MapClusterPt u atTop (U.cell ω)}

theorem state_compact (reg : Fit D δ U.initialHeight ω) :
    IsCompact (U.states ω) := by
  have hc := U.box_compact δ D.B
  refine hc.of_isClosed_subset ?_ fun _ hu ↦
    hc.isClosed.mem_of_mapClusterPt hu (Eventually.of_forall (U.in_box ω reg))
  exact isClosed_setOfPred_clusterPt

end PMix.Lineage.Atlas
end
