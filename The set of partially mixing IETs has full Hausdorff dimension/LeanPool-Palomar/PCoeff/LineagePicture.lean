module

public import PCoeff.LineageCarry
public import PCoeff.LineageReelDecomposition
public import PMix.PictureExact
public import PMix.PictureJoint
public import PMix.PictureCarry
public import PMix.PictureStep
public import PMix.PictureMatch

/-! # Identification of recording marginals and joint law -/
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



variable {k : ℕ → ℕ} {v : U.states ω} {J L : ProbabilityMeasure Picture}

include A in
theorem reframe_record (j k : ℕ) :
    MeasurePreserving (Prod.map (reframe U ω j) (id : Plane → Plane))
      (recordLaw U ω (j+1) k) (recordLaw U ω j k) := by
  have ho := A.record_mp (j+1) k
  have hm : Measurable (Prod.map (reframe U ω j) (id : Plane → Plane)) :=
    (A.reframe_preserves j k).measurable.prodMap measurable_id
  have he : Prod.map (reframe U ω j) (id : Plane → Plane) ∘ recordAt U ω (j+1) k =ᵐ[μ.prod μ]
      recordAt U ω j k := by
    filter_upwards [square_full,(toss_mp (R₀:=U.docket) (U.normalized ω) k).quasiMeasurePreserving.ae
      square_full] with p hp hk
    exact Prod.ext (Prod.ext (A.rescan_scan j hp) (A.rescan_scan j hk)) rfl
  refine ⟨hm,?_⟩
  rw [← ho.map_eq,Measure.map_map hm ho.measurable,Measure.map_congr he]
  exact (A.record_mp j k).map_eq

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



variable {k : ℕ → ℕ} {v : U.states ω} {J L : ProbabilityMeasure Picture}

def joint (u : U.states ω) (J : ProbabilityMeasure Picture) :=
  (J : Measure Picture).map (Prod.map (A.Frame u).snapBack (id : Plane → Plane))

theorem joint_mp (u : U.states ω) (J : ProbabilityMeasure Picture) :
    MeasurePreserving (Prod.map (A.Frame u).snapBack (id : Plane → Plane)) J (A.joint u J) :=
  ⟨(A.Frame u).mdecode.prodMap measurable_id,rfl⟩

theorem joint_first (u : U.states ω) (J : ProbabilityMeasure Picture) :
    MeasurePreserving Prod.fst (A.joint u J) (A.intrinsic u (J.map Prod.fst)) := by
  refine ⟨measurable_fst,?_⟩
  rw [joint,Measure.map_map measurable_fst (A.joint_mp u J).measurable,intrinsic]
  change _ = ((J : Measure Picture).map Prod.fst).map _
  rw [Measure.map_map (A.Frame u).mdecode measurable_fst]
  rfl

theorem joint_old (u : U.states ω) (J : ProbabilityMeasure Picture) :
    MeasurePreserving Prod.snd (A.joint u J) (J.map Prod.snd : Measure Plane) := by
  refine ⟨measurable_snd,?_⟩
  rw [joint,Measure.map_map measurable_snd (A.joint_mp u J).measurable]
  rfl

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



variable {k : ℕ → ℕ} {v : U.states ω} {J L : ProbabilityMeasure Picture}

theorem retained_step (h : U.Link u.val v.val) (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hb' : Tendsto (fun j ↦ U.cell ω (b j+1)) atTop (𝓝 v.val))
    (hj : Tendsto (fun j ↦ recordLaw U ω (b j) (k j)) atTop (𝓝 J))
    (hl : Tendsto (fun j ↦ recordLaw U ω (b j+1) (k j)) atTop (𝓝 L)) :
    MeasurePreserving (Prod.map (Prod.map (A.unwind u) (A.unwind u)) (id : Plane → Plane))
      (L : Measure Picture) (J : Measure Picture) := by
  have hm := A.both (b := fun j ↦ b j+1) (u := v) hb'
    (A.picture_limit (b := fun j ↦ b j+1) hl)
  refine Weak.retained (T := reframe U ω ∘ b) hl (fun j ↦ A.reframe_record _ (k j))
    ((A.unwind_meas u).prodMap (A.unwind_meas u)) ?_ hj
  have hf := A.approach_rescan h hb
  filter_upwards [hm.fst.quasiMeasurePreserving.ae hf,hm.snd.quasiMeasurePreserving.ae hf]
    with p hp hq
  exact Weak.Approaches.pair (p := p) hp hq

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



variable {k : ℕ → ℕ} {v : U.states ω} {J L : ProbabilityMeasure Picture}

theorem joint_step (h : U.Link u.val v.val) (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hb' : Tendsto (fun j ↦ U.cell ω (b j+1)) atTop (𝓝 v.val))
    (hj : Tendsto (fun j ↦ recordLaw U ω (b j) (k j)) atTop (𝓝 J))
    (hl : Tendsto (fun j ↦ recordLaw U ω (b j+1) (k j)) atTop (𝓝 L)) :
    MeasurePreserving (Prod.map (Route.pairMap (A.Frame u) (A.Frame v) u.val.2.1)
      (id : Plane → Plane)) (A.joint v L) (A.joint u J) := by
  have hm := A.both (b := fun j ↦ b j+1) (u := v) hb'
    (A.picture_limit (b := fun j ↦ b j+1) hl)
  have hc := A.retained_step h hb hb' hj hl
  have hf := ((A.returns h).pair_emb (A.Frame u) (A.Frame v)).measurable.prodMap
    (measurable_id (α := Plane))
  have hg := (A.joint_mp u J).comp hc
  have hp : MeasurePreserving (Prod.fst : Picture → Graph) L (L.map Prod.fst) :=
    ⟨measurable_fst,rfl⟩
  refine ⟨hf,?_⟩
  rw [joint,Measure.map_map hf (A.joint_mp v L).measurable]
  refine Eq.trans (Measure.map_congr ?_) hg.map_eq
  filter_upwards [hp.quasiMeasurePreserving.ae (A.carry_decode hm u)] with p h'
  exact Prod.ext h'.symm rfl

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



variable {k : ℕ → ℕ} {v : U.states ω} {J L : ProbabilityMeasure Picture}

include A in
theorem matching (hk : Tendsto k atTop atTop) :
    ∃ a b : ℕ → ℕ, Tendsto a atTop atTop ∧ Tendsto b atTop atTop ∧
    ∀ j, (U.scaleAt ω (b j))⁻¹ * (k (a j) : ℝ) ∈ Icc 2 (2*D.B) := by
  have ht : Tendsto (fun j ↦ (k j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hu (j : ℕ) : ∃ a ≥ j, 2 * U.scaleAt ω j ≤ (k a : ℝ) :=
    ((eventually_ge_atTop j).and (ht.eventually (eventually_ge_atTop _))).exists
  choose a ha h using hu
  choose b hb h₁ h₂ using fun j ↦ pick_scale A.reg j (h j)
  refine ⟨a,b,tendsto_atTop_mono ha tendsto_id,tendsto_atTop_mono hb tendsto_id,fun j ↦ ?_⟩
  rw [mem_Icc,le_inv_mul_iff₀ (A.scale_pos _),inv_mul_le_iff₀ (A.scale_pos _),
    mul_comm (U.scaleAt ω (b j)) 2,mul_comm (U.scaleAt ω (b j)) (2*D.B)]
  exact ⟨h₁ j,h₂ j⟩

end Admitted
end PMix.Lineage.Atlas
end
