module

public import PCoeff.LineageChords
public import PCoeff.LineageReverse
public import PMix.MarkedBase
public import PMix.MarkedActual
public import PMix.MarkedLift
public import PMix.MarkedStep

/-! # Compact marked films, adjacent scales and phase support -/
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
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096

open PMix.Twist
variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}


namespace Marked

abbrev Mark (n : ℕ) (ι : Type) := ι → ProbabilityMeasure (Book (n+2))
abbrev Panel (U : Atlas n) (ι : Type) := U.Screen × Mark n ι
abbrev Film (U : Atlas n) (ι : Type) := ℤ → Panel U ι

def screen (U : Atlas n) (ω : ℕ → Fin U.m) (M : ι → ProbabilityMeasure ℝ) (b k : ℕ) :
    Panel U ι :=
  (U.screen ω b k, fun i ↦ marked U ω (M i) b)

def film (U : Atlas n) (ω : ℕ → Fin U.m) (M : ι → ProbabilityMeasure ℝ) (b k : ℕ) :
    Film U ι :=
  fun l ↦ screen U ω M ((b:ℤ)+l).toNat k

def strip (z : Film U ι) : U.Tape := fun l ↦ (z l).1

omit [Countable ι] in
theorem strip_cont : Continuous (strip : Film U ι → U.Tape) :=
  continuous_pi fun l ↦ (continuous_apply l).fst

omit [Countable ι] in
theorem strip_shadow {z w : Film U ι} (h : w ∈ shadow z) : strip w ∈ shadow (strip z) := by
  have hu : MapClusterPt w atTop (past z) := h
  exact hu.continuousAt_comp strip_cont.continuousAt

def box (U : Atlas n) (ω : ℕ → Fin U.m) (ι : Type) (δ B : ℝ) : Set (Panel U ι) :=
  U.boundsFor ω δ B ×ˢ univ.pi (fun _ ↦ chamber (n+2))

omit [Countable ι] in
include A in
theorem box_compact : IsCompact (box U ω ι δ D.B) :=
  A.compact_bounds.prod (isCompact_univ_pi fun _ ↦ chamber_compact)

omit [Countable ι] in
include A in
theorem screen_in (b k : ℕ) : screen U ω M b k ∈ box U ω ι δ D.B :=
  ⟨A.screen_in b k,fun i _ ↦ subset_closure (mem_range.mpr ⟨(U.roofAt ω b,M i),rfl⟩)⟩

end Marked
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
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096

open PMix.Twist
variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}

namespace Marked
variable {z w : Film U ι} {b k : ℕ → ℕ}

def actual (U : Atlas n) (ω : ℕ → Fin U.m) (M : ι → ProbabilityMeasure ℝ) :=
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
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096

open PMix.Twist
variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}

namespace Marked
variable {z w : Film U ι} {b k : ℕ → ℕ}


theorem strip_real (hz : z ∈ actual U ω M) : strip z ∈ U.actual ω := by
  obtain ⟨b,k,hb,hk,ht⟩ := actual_realize hz
  exact Atlas.actual_of hb hk (strip_cont.continuousAt.tendsto.comp ht)

include A in
theorem lift_tape (M : ι → ProbabilityMeasure ℝ) {v : U.Tape} (hv : v ∈ U.actual ω) :
    ∃ z ∈ actual U ω M, strip z = v := by
  obtain ⟨b,k,hb,hk,ht⟩ := Atlas.actual_realize hv
  have hc := isCompact_univ_pi fun _ : ℤ ↦ box_compact (ι:=ι) A
  obtain ⟨z,_,a,ha,hl⟩ := hc.tendsto_subseq (x:=fun j ↦ film U ω M (b j) (k j))
    (fun _ _ _ ↦ screen_in A _ _)
  refine ⟨z,actual_of (b:=b ∘ a) (k:=k ∘ a) (hb.comp ha.tendsto_atTop)
    (hk.comp ha.tendsto_atTop) hl,?_⟩
  exact tendsto_nhds_unique (strip_cont.continuousAt.tendsto.comp hl)
    (ht.comp ha.tendsto_atTop)
theorem realize_adjacent (hz : z ∈ actual U ω M) :
    ∃ b k : ℕ → ℕ, Tendsto b atTop atTop ∧ Tendsto k atTop atTop ∧
      Tendsto (fun j ↦ screen U ω M (b j) (k j)) atTop (𝓝 (z 0)) ∧
      Tendsto (fun j ↦ screen U ω M (b j+1) (k j)) atTop (𝓝 (z 1)) := by
  obtain ⟨b,k,hb,hk,ht⟩ := actual_realize hz
  refine ⟨b,k,hb,hk,?_,?_⟩
  · simpa only [film,add_zero,Int.toNat_natCast] using tendsto_pi_nhds.mp ht 0
  have he (j : ℕ) : ((j:ℤ)+1).toNat = j+1 := by omega
  simpa only [film,he] using tendsto_pi_nhds.mp ht 1


end Marked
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
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096

open PMix.Twist
variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}

namespace Marked
variable {z w : Film U ι} {b k : ℕ → ℕ}


theorem next (hz : z ∈ actual U ω M) (i : ι) :
    ((z 0).2 i).map (U.advance (z 0).1.1.2.2.1) = (z 1).2 i := by
  obtain ⟨b,k,_,_,ht,hs⟩ := realize_adjacent hz
  exact advance_limit (U:=U) (ω:=ω) (M:=M i) (b:=b) (tendsto_pi_nhds.mp ht.snd_nhds i)
    (tendsto_pi_nhds.mp hs.snd_nhds i) ht.fst_nhds.fst_nhds.snd_nhds.snd_nhds.fst_nhds

theorem tuned (hz : z ∈ actual U ω M) (i : ι) :
    ∀ᵐ x ∂((z 0).2 i : Measure (Book (n+2))), Tuned x := by
  obtain ⟨b,k,_,_,ht,_⟩ := realize_adjacent hz
  exact tuned_limit (U:=U) (ω:=ω) (M:=M i) (b:=b) (tendsto_pi_nhds.mp ht.snd_nhds i)

theorem sings (hz : z ∈ actual U ω M) (i : ι) (u : U.states ω) :
    ∀ᵐ x ∂((z 0).2 i : Measure (Book (n+2))), (A.Frame u).Sings x := by
  obtain ⟨b,k,_,_,ht,_⟩ := realize_adjacent hz
  exact A.sings_limit (M:=M i) (b:=b) u (tendsto_pi_nhds.mp ht.snd_nhds i)

theorem exit (hz : z ∈ actual U ω M) (i : ι)
    (hd : Cascade.Diffuse (M i) (U.roofAt ω)) :
    ExitNull ((z 0).2 i : Measure (Book (n+2))) := by
  obtain ⟨b,k,hb,_,ht,_⟩ := realize_adjacent hz
  exact exit_null hd hb (tendsto_pi_nhds.mp ht.snd_nhds i)

end Marked
end PMix.Lineage.Atlas
end
