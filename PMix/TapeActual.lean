module

public import PMix.TapeBase

/-! # Realized histories and stability under arbitrary fixed changes of level -/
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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096
variable {z w : U.Tape} {b k : ℕ → ℕ} {ρ : CouplingSpace}

def actual (U : Atlas n) (ω : ℕ → Fin U.L.m) :=
  {z : U.Tape | MapClusterPt z (atTop : Filter (ℕ × ℕ)) (Function.uncurry (U.tape ω))}

theorem actual_closed : IsClosed (U.actual ω) := isClosed_setOfPred_clusterPt

theorem actual_of (hb : Tendsto b atTop atTop) (hk : Tendsto k atTop atTop)
    (hz : Tendsto (fun j ↦ U.tape ω (b j) (k j)) atTop (𝓝 z)) :
    z ∈ U.actual ω := by
  have ht : Tendsto (fun j ↦ (b j,k j)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact hb.prodMk hk
  exact MapClusterPt.of_comp ht hz.mapClusterPt

theorem actual_realize (hz : z ∈ U.actual ω) :
    ∃ b k : ℕ → ℕ, Tendsto b atTop atTop ∧ Tendsto k atTop atTop ∧
      Tendsto (fun j ↦ U.tape ω (b j) (k j)) atTop (𝓝 z) := by
  have h : MapClusterPt z (atTop : Filter (ℕ × ℕ)) (Function.uncurry (U.tape ω)) := hz
  obtain ⟨p,ht,hp⟩ := h.exists_seq_tendsto
  rw [← prod_atTop_atTop_eq] at hp
  exact ⟨_,_,hp.fst,hp.snd,ht⟩

end PMix.Reversal.Atlas
