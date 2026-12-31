module

public import PCoeff.LineagePicture
public import PMix.TapeBase
public import PMix.TapeActual
public import PMix.TapeShift
public import PMix.TapeAdjacent
public import PMix.TapeIndex

/-! # Simultaneous observations at adjacent scales -/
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

abbrev Screen (U : Atlas n) := U.Cell × ProbabilityMeasure Picture
abbrev Tape (U : Atlas n) := ℤ → U.Screen

def screen (U : Atlas n) (ω : ℕ → Fin U.m) (m k : ℕ) : U.Screen :=
  (U.cell ω m,recordLaw U ω m k)

def sampleTape (U : Atlas n) (ω : ℕ → Fin U.m) (m k : ℕ) : U.Tape :=
  fun i ↦ U.screen ω ((m:ℤ)+i).toNat k

def boundsFor (U : Atlas n) (ω : ℕ → Fin U.m) (δ c : ℝ) :=
  U.box δ c ×ˢ framesAt U ω

include A in
theorem Admitted.compact_bounds :
    IsCompact (U.boundsFor ω δ D.B) :=
  (U.box_compact _ _).prod A.frames_compact

include A in
theorem Admitted.screen_in (m k : ℕ) : U.screen ω m k ∈ U.boundsFor ω δ D.B :=
  ⟨U.in_box ω A.reg m,subset_closure (mem_range.mpr ⟨(m,k),rfl⟩)⟩

include A in
theorem Admitted.tape_extract (b k : ℕ → ℕ) :
    ∃ z : U.Tape, ∃ a : ℕ → ℕ, StrictMono a ∧
      Tendsto (fun j ↦ U.sampleTape ω (b (a j)) (k (a j))) atTop (𝓝 z) := by
  have hc := isCompact_univ_pi fun _ : ℤ ↦ A.compact_bounds
  obtain ⟨z,_,a,ha,ht⟩ := hc.tendsto_subseq (x := fun j ↦ U.sampleTape ω (b j) (k j))
    (fun j i _ ↦ A.screen_in _ _)
  exact ⟨z,a,ha,ht⟩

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
variable {z w : U.Tape} {b k : ℕ → ℕ} {ρ : CouplingSpace}

def actual (U : Atlas n) (ω : ℕ → Fin U.m) :=
  {z : U.Tape | MapClusterPt z (atTop : Filter (ℕ × ℕ)) (Function.uncurry (U.sampleTape ω))}

theorem actual_closed : IsClosed (U.actual ω) := isClosed_setOfPred_clusterPt

theorem actual_of (hb : Tendsto b atTop atTop) (hk : Tendsto k atTop atTop)
    (hz : Tendsto (fun j ↦ U.sampleTape ω (b j) (k j)) atTop (𝓝 z)) :
    z ∈ U.actual ω := by
  have ht : Tendsto (fun j ↦ (b j,k j)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact hb.prodMk hk
  exact MapClusterPt.of_comp ht hz.mapClusterPt

theorem actual_realize (hz : z ∈ U.actual ω) :
    ∃ b k : ℕ → ℕ, Tendsto b atTop atTop ∧ Tendsto k atTop atTop ∧
      Tendsto (fun j ↦ U.sampleTape ω (b j) (k j)) atTop (𝓝 z) := by
  have h : MapClusterPt z (atTop : Filter (ℕ × ℕ)) (Function.uncurry (U.sampleTape ω)) := hz
  obtain ⟨p,ht,hp⟩ := h.exists_seq_tendsto
  rw [← prod_atTop_atTop_eq] at hp
  exact ⟨_,_,hp.fst,hp.snd,ht⟩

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

variable {z w : U.Tape} {b k : ℕ → ℕ} {ρ : CouplingSpace}

theorem actual_move (hz : z ∈ U.actual ω) (i : ℤ) : move i z ∈ U.actual ω := by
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
  simp only [Function.comp_apply,move,sampleTape]
  congr 1
  unfold d
  omega

theorem actual_shadow (hz : z ∈ U.actual ω) (hw : w ∈ shadow z) : w ∈ U.actual ω :=
  actual_closed.mem_of_mapClusterPt (show MapClusterPt w atTop (past z) from hw)
    (Eventually.of_forall fun j ↦ actual_move hz (-j))

include A in
theorem Admitted.tape_in (hz : z ∈ U.actual ω) (i : ℤ) :
    z i ∈ U.boundsFor ω δ D.B := by
  obtain ⟨b,k,_,_,ht⟩ := actual_realize hz
  have h := tendsto_pi_nhds.mp ht i
  exact A.compact_bounds.isClosed.mem_of_tendsto h (.of_forall fun _ ↦ A.screen_in _ _)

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

variable {z w : U.Tape} {b k : ℕ → ℕ} {ρ : CouplingSpace}

theorem realize_adjacent (hz : z ∈ U.actual ω) :
    ∃ b k : ℕ → ℕ, Tendsto b atTop atTop ∧ Tendsto k atTop atTop ∧
      Tendsto (fun j ↦ U.screen ω (b j) (k j)) atTop (𝓝 (z 0)) ∧
      Tendsto (fun j ↦ U.screen ω (b j+1) (k j)) atTop (𝓝 (z 1)) := by
  obtain ⟨b,k,hb,hk,ht⟩ := actual_realize hz
  refine ⟨b,k,hb,hk,?_,?_⟩
  · simpa only [sampleTape,add_zero,Int.toNat_natCast] using tendsto_pi_nhds.mp ht 0
  have he (j : ℕ) : ((j:ℤ)+1).toNat = j+1 := by omega
  simpa only [sampleTape,he] using tendsto_pi_nhds.mp ht 1

theorem actual_state (hz : z ∈ U.actual ω) : (z 0).1 ∈ U.states ω := by
  obtain ⟨b,k,hb,_,ht,_⟩ := realize_adjacent hz
  exact MapClusterPt.of_comp hb (show Tendsto (U.cell ω ∘ b) atTop (𝓝 (z 0).1) from
    ht.fst_nhds).mapClusterPt

include A in
theorem Admitted.actual_link (hz : z ∈ U.actual ω) : U.Link (z 0).1 (z 1).1 := by
  obtain ⟨b,k,_,_,ht,hs⟩ := realize_adjacent hz
  exact U.link_closed.mem_of_tendsto (ht.fst_nhds.prodMk_nhds hs.fst_nhds)
    (.of_forall fun j ↦ U.cell_link ω A.reg (b j))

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

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]

structure Index (U : Atlas n) (ω : ℕ → Fin U.m) (Y : Type)
    [MeasurableSpace Y] [TopologicalSpace Y] where
  shift : Y ≃ᵐ Y
  play : Y → U.Tape
  cont : Continuous play
  real : ∀ y, play y ∈ U.actual ω
  next : ∀ y, play (shift y) = move 1 (play y)

namespace Index
variable (I : U.Index ω Y)

def node (y : Y) : U.states ω := ⟨(I.play y 0).1, actual_state (I.real y)⟩

def pairLaw (y : Y) := (I.play y 0).2.map Prod.fst

omit [OpensMeasurableSpace Y] in
theorem node_cont : Continuous I.node :=
  (((continuous_apply (0:ℤ)).comp I.cont).fst).subtype_mk _

omit [OpensMeasurableSpace Y] in
theorem law_cont : Continuous I.pairLaw := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have h := ((continuous_apply (0:ℤ)).comp I.cont).snd.tendsto y
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_fst

def kernel : Kernel Y Graph := Weak.kernel I.law_cont

instance : IsMarkovKernel I.kernel := by unfold kernel; infer_instance

omit [OpensMeasurableSpace Y] in
theorem next_zero (y : Y) : I.play (I.shift y) 0 = I.play y 1 := by
  rw [I.next,move,zero_add]

def reel : Reel A Y where
  step := I.shift
  state := I.node
  meas := I.node_cont.measurable
  link y := by
    change U.Link (I.play y 0).1 (I.play (I.shift y) 0).1
    rw [I.next_zero]
    exact A.actual_link (I.real y)

end Index
end PMix.Lineage.Atlas
end
