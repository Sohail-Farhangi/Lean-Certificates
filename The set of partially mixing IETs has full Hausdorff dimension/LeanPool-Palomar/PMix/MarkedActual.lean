module

public import PMix.MarkedBase

/-! # Realization, shifts and limits of marked histories -/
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

open PMix.Twist
variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}

namespace Marked
variable {z w : Film U ι} {b k : ℕ → ℕ}

def actual (U : Atlas n) (ω : ℕ → Fin U.L.m) (M : ι → ProbabilityMeasure ℝ) :=
  {z : Film U ι | MapClusterPt z (atTop : Filter (ℕ × ℕ)) (Function.uncurry (film U ω M))}

omit [Countable ι] in
theorem actual_closed : IsClosed (actual U ω M) := isClosed_setOfPred_clusterPt

omit [Countable ι] in
theorem actual_of (hb : Tendsto b atTop atTop) (hk : Tendsto k atTop atTop)
    (hz : Tendsto (fun j ↦ film U ω M (b j) (k j)) atTop (𝓝 z)) :
    z ∈ actual U ω M := by
  have ht : Tendsto (fun j ↦ (b j,k j)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact hb.prodMk hk
  exact MapClusterPt.of_comp ht hz.mapClusterPt

theorem actual_realize (hz : z ∈ actual U ω M) :
    ∃ b k : ℕ → ℕ, Tendsto b atTop atTop ∧ Tendsto k atTop atTop ∧
      Tendsto (fun j ↦ film U ω M (b j) (k j)) atTop (𝓝 z) := by
  have h : MapClusterPt z (atTop : Filter (ℕ × ℕ)) (Function.uncurry (film U ω M)) := hz
  obtain ⟨p,ht,hp⟩ := h.exists_seq_tendsto
  rw [← prod_atTop_atTop_eq] at hp
  exact ⟨_,_,hp.fst,hp.snd,ht⟩

theorem actual_move (hz : z ∈ actual U ω M) (i : ℤ) : move i z ∈ actual U ω M := by
  obtain ⟨b,k,hb,hk,ht⟩ := actual_realize hz
  let d j := ((b j:ℤ)+i).toNat
  have hd : Tendsto d atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [hb.eventually (eventually_ge_atTop (n+(-i).toNat))] with j hj
    unfold d
    omega
  apply actual_of hd hk
  refine ((continuous_move i).continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards [hb.eventually (eventually_ge_atTop (-i).toNat)] with j hj
  funext a
  simp only [Function.comp_apply,move,film]
  congr 1
  unfold d
  omega

theorem actual_shadow (hz : z ∈ actual U ω M) (hw : w ∈ shadow z) : w ∈ actual U ω M :=
  actual_closed.mem_of_mapClusterPt (show MapClusterPt w atTop (past z) from hw)
    (Eventually.of_forall fun j ↦ actual_move hz (-j))

include A in
theorem film_in (hz : z ∈ actual U ω M) (i : ℤ) :
    z i ∈ box U ω ι δ D.B := by
  obtain ⟨b,k,_,_,ht⟩ := actual_realize hz
  have h := tendsto_pi_nhds.mp ht i
  exact (box_compact A).isClosed.mem_of_tendsto h (.of_forall fun _ ↦ screen_in A _ _)


end Marked
end PMix.Reversal.Atlas
