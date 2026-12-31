module

public import PCoeff.LineageFamily
public import PMix.DepthBase
public import PMix.DepthStep
public import PMix.DepthScale
public import PMix.DepthPath

/-! # Reverse path of limit observations -/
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


def Depth (U : Atlas n) (ω : ℕ → Fin U.m) := ↥(U.actual ω)

namespace Depth
variable (z : Depth U ω)

def frameAt (i : ℕ) := z.val (-(i:ℤ))

def state (i : ℕ) : U.states ω :=
  ⟨(z.frameAt i).1,by
    have h := actual_state (actual_move z.property (-(i:ℤ)))
    simpa only [move,zero_add,frameAt] using h⟩

abbrev C (i : ℕ) := A.Frame (z.state i)

def law (i : ℕ) := A.joint (z.state i) (z.frameAt i).2

def step (i : ℕ) := (z.state (i+1)).val.2.1

theorem adjacent (i : ℕ) :
    move (-((i+1:ℕ):ℤ)) z.val 0 = z.frameAt (i+1) ∧
    move (-((i+1:ℕ):ℤ)) z.val 1 = z.frameAt i := by
  simp only [move,zero_add,frameAt,show 1 + -((i+1:ℕ):ℤ) = -(i:ℤ) by omega,and_self]

include A in
theorem link (i : ℕ) : U.Link (z.state (i+1)).val (z.state i).val := by
  have h := A.actual_link (actual_move z.property (-((i+1:ℕ):ℤ)))
  rw [(z.adjacent i).1,(z.adjacent i).2] at h
  exact h

end Depth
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


namespace Depth
variable (z : Depth U ω)

theorem returns (i : ℕ) :
    Turn (A.Frame (z.state (i+1))) (A.Frame (z.state i)) (z.step i) :=
  A.returns (z.link A i)

theorem step_law (i : ℕ) :
    MeasurePreserving (Prod.map (Route.pairMap (z.C A (i+1)) (z.C A i) (z.step i))
      (id : Plane → Plane)) (z.law A i) (z.law A (i+1)) := by
  obtain ⟨b,k,_,_,h,h'⟩ := realize_adjacent (actual_move z.property (-((i+1:ℕ):ℤ)))
  rw [(z.adjacent i).1] at h
  rw [(z.adjacent i).2] at h'
  exact A.joint_step (b := b) (k := k) (u := z.state (i+1)) (v := z.state i)
    (z.link A i) h.fst_nhds h'.fst_nhds h.snd_nhds h'.snd_nhds

end Depth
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


namespace Depth
variable (z : Depth U ω)

def scale : ℕ → ℝ
  | 0 => 1
  | j+1 => z.step j * scale j

theorem down (i : ℕ) :
    Turn (A.Frame (z.state i)) (A.Frame (z.state 0)) (z.scale i) := by
  induction i with
  | zero => exact Route.identity _
  | succ i ih => exact (z.returns A i).comp ih

include A in
theorem scale_bound (i : ℕ) : z.scale i ≤ ((2:ℝ)⁻¹)^i := by
  induction i with
  | zero => exact le_of_eq (pow_zero _).symm
  | succ i ih =>
    rw [scale,pow_succ']
    exact mul_le_mul (A.ratio (z.state (i+1))).2 ih (z.down A i).pos.le (by positivity)

include A in
theorem scale_limit : Tendsto z.scale atTop (𝓝 0) :=
  squeeze_zero (fun i ↦ (z.down A i).pos.le) (z.scale_bound A)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))

def lower (i : ℕ) := Route.unwrap (z.C A i) (z.C A 0) (z.scale i)

theorem lower_succ (i : ℕ) (p : (z.C A 0).Points) :
    z.lower A (i+1) p = Route.unwrap (z.C A (i+1)) (z.C A i) (z.step i) (z.lower A i p) :=
  (Route.compose _ _ _ (z.returns A i) (z.down A i) p).symm

theorem lower_mp (i : ℕ) :
    MeasurePreserving (z.lower A i) (z.C A 0).area (z.C A i).area :=
  (z.down A i).preserve _ _

end Depth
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


namespace Depth
variable (z : Depth U ω)

open PMix.Isolation
variable {t L ε k R a : ℝ} {i j : ℕ}

def atIndex (l : ℤ) : U.states ω :=
  ⟨(z.val l).1,by simpa only [move,zero_add] using actual_state (actual_move z.property l)⟩

def forward (b : ℕ) : U.Path ω where
  pt j := z.atIndex ((j:ℤ)-b)
  edge j := by
    have h := A.actual_link (actual_move z.property ((j:ℤ)-b))
    simp only [move,zero_add] at h
    rw [show 1+((j:ℤ)-b) = ((j+1:ℕ):ℤ)-b by omega] at h
    exact h

theorem along (b j i : ℕ) (h : j+i=b) :
    (z.forward A b).pt j = z.state i := by
  change z.atIndex ((j:ℤ)-b) = z.atIndex (-(i:ℤ))
  congr 1
  omega

theorem along_scale (b j i : ℕ) (h : j+i=b) :
    z.scale b = (z.forward A b).scale j * z.scale i := by
  induction j generalizing i with
  | zero =>
    rw [Path.scale,one_mul]
    congr 1
    omega
  | succ j ih =>
    have he : j+(i+1)=b := by omega
    rw [ih (i+1) he,Path.scale,z.along A b j (i+1) he,scale,mul_assoc]
    rfl

end Depth
end PMix.Lineage.Atlas
end
