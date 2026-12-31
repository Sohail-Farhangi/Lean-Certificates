module

public import PCoeff.LineageRecord
public import PMix.SeenInvariant
public import PMix.SeenVertical
public import PMix.SeenResize
public import PMix.SeenShrink

/-! # Vertical invariance and backward displacement of geometric laws -/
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



variable {k : ℕ → ℕ} {J : ProbabilityMeasure Graph}

theorem invariant (ht : 0 ≤ t) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hj : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 J)) :
    MeasurePreserving (A.motion u t) J J := by
  have hm := A.both hb hj
  exact Weak.both (T := translate U ω t ∘ b) (S := A.flow u t) hj
    (fun j ↦ A.march_preserves (b j) (k j) t) (A.flow_meas u t)
    (A.approach ht hbig hb) hm.fst hm.snd

end Admitted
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



variable {k : ℕ → ℕ} {J : ProbabilityMeasure Graph}

def intrinsic (u : U.states ω) (J : ProbabilityMeasure Graph) :=
  (J : Measure Graph).map (A.Frame u).snapBack

theorem conjugate (u : U.states ω) (s : ℝ) :
    (A.Frame u).V.together.move s ∘ (A.Frame u).snapBack =
      (A.Frame u).snapBack ∘ A.motion u s :=
  funext fun z ↦ ((A.Frame u).decode_snap
    ((A.Frame u).V.together.move s ((A.Frame u).snapBack z))).symm

theorem intrinsic_preserves (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hj : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 J)) (s : ℝ) :
    MeasurePreserving ((A.Frame u).V.together.move s) (A.intrinsic u J) (A.intrinsic u J) := by
  let C := A.Frame u
  have h (t : ℝ) (ht : 0 ≤ t) :
      MeasurePreserving (C.V.together.move t) (A.intrinsic u J) (A.intrinsic u J) := by
    refine ⟨C.both_meas t,?_⟩
    unfold intrinsic
    rw [Measure.map_map (C.both_meas t) C.mdecode,A.conjugate,← Measure.map_map C.mdecode
      (A.motion_meas u t),(A.invariant ht hbig hb hj).map_eq]
  rcases le_total 0 s with hs|hs
  · exact h s hs
  have ht := h (-s) (neg_nonneg.mpr hs)
  refine ⟨C.both_meas s,?_⟩
  have he : C.V.together.move s ∘ C.V.together.move (-s) = id := by
    ext1 p
    rw [Function.comp_apply,← C.V.together.add,neg_add_cancel,C.V.together.zero]
    rfl
  conv_lhs => rw [← ht.map_eq,Measure.map_map (C.both_meas s) ht.measurable,he,Measure.map_id]

end Admitted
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



def rescan (U : Atlas n) (ω : ℕ → Fin U.m) (j : ℕ) (p : Plane) :=
  resolve U ω j (planeStretch (U.shrinkAt ω j 1) p)

include A in
theorem resize_source (j : ℕ) (p : Plane) :
    source U.docket (U.parameter ω) (U.scaleAt ω j) (planeStretch (U.shrinkAt ω j 1) p) =
    source U.docket (U.parameter ω) (U.scaleAt ω (j+1)) p := by
  have h := (A.scale_pos j).ne'
  have k := (A.scale_pos (j+1)).ne'
  obtain ⟨a,b⟩ := p
  unfold source
  congr 1
  ext <;> simp only [planeStretch,Prod.map_apply,shrinkAt] <;> field_simp

include A in
theorem rescan_scan (j : ℕ) (hp : p ∈ squareUnit) :
    rescan U ω j ((U.stage ω (j+1)).scan p) = (U.stage ω j).scan p := by
  have h : source U.docket (U.parameter ω) (U.scaleAt ω (j+1)) ((U.stage ω (j+1)).scan p) = p :=
    (U.stage ω (j+1)).source_scan (U.normalized ω) (A.scale_pos _) hp
  rw [rescan,resolve,A.resize_source,h]

include A in
theorem mrescan (j : ℕ) : Measurable (rescan U ω j) :=
  (A.scan_mp j).measurable.comp ((msource _).comp
    (planeStretch_area (div_pos (A.scale_pos j) (A.scale_pos (j+1))).ne').measurable)

end Admitted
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



variable {v : U.states ω}

include A in
theorem base_shrink (h : U.Link u.val v.val) (hp : p ∈ domain U.ch.row v.val.1.1 v.val.1.2) :
    (planeStretch u.val.2.1 p).1 ∈ base u.val.1.1 ∧ 0 ≤ (planeStretch u.val.2.1 p).2 := by
  obtain ⟨l,hl,he,_⟩ := (A.returns h).path
  have hc := (A.ratio u).1
  have hw : ∀ i, 0 < (u.val.2.1 • v.val.1.1) i :=
    fun i ↦ mul_pos hc ((A.Frame v).pos i)
  have hf : u.val.2.1 • v.val.1.1 ≤ u.val.1.1 := width_mono he
  obtain ⟨i,hi,hy⟩ := hp
  have hx := (piece_smul hc).mpr hi
  have hr := U.docket.sound
  have hm := piece_subset_base hr.1 (fun j ↦ (hr.2.2 j).1) hw i hx
  exact ⟨⟨hm.1,hm.2.trans_le (Finset.sum_le_sum fun k _ ↦ hf k)⟩,
    mul_nonneg (inv_pos.mpr hc).le hy.1⟩

end Admitted
end PMix.Lineage.Atlas
end
