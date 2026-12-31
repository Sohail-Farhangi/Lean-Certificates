module

public import PCoeff.LineageMotion
public import PMix.SeenApproachBack
public import PMix.SeenReframe
public import PMix.SeenCarried
public import PMix.SeenTransport
public import PMix.SeenCompact

/-! # Compactness, re-framing, and transport between limit levels -/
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



variable {v : U.states ω}

def unwind (u : U.states ω)  : Plane → Plane :=
  (A.Frame u).read ∘ (fun z : Plane ↦ (A.Frame u).put z.1 z.2) ∘ planeStretch u.val.2.1

theorem unwind_meas (u : U.states ω) : Measurable (A.unwind u) :=
  (A.Frame u).read_meas.comp (((A.Frame u).mput).comp
    (planeStretch_area (A.ratio u).1.ne').measurable)

theorem approach_rescan (h : U.Link u.val v.val)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    ∀ᵐ p ∂volume.restrict (domain U.ch.row v.val.1.1 v.val.1.2),
      Weak.Approaches (rescan U ω ∘ b) (A.unwind u) p := by
  have hc := (A.ratio u).1
  have hd := (planeStretch_area hc.ne').quasiMeasurePreserving.ae
    (generic_plane (A.Frame u).field 0)
  filter_upwards [ae_restrict_mem (domain_meas U.ch.row _ _),ae_restrict_of_ae hd]
    with p hp ⟨hx,hy⟩
  rw [add_zero] at hy
  obtain ⟨hi,hn⟩ := A.base_shrink h hp
  apply Weak.by_seq
  intro a ha z hz
  have ht : Tendsto (fun j ↦ U.shrinkAt ω (b (a j)) 1) atTop (𝓝 u.val.2.1) :=
    hb.snd_nhds.fst_nhds.comp ha
  have hf : Tendsto (fun j ↦ planeStretch (U.shrinkAt ω (b (a j)) 1) (z j))
      atTop (𝓝 (planeStretch u.val.2.1 p)) :=
    (ht.mul hz.fst_nhds).prodMk_nhds ((ht.inv₀ hc.ne').mul hz.snd_nhds)
  exact (A.scan_limit (b := b ∘ a) (hb.comp ha) hf hi hn hx hy).2.2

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



def reframe (U : Atlas n) (ω : ℕ → Fin U.m) (j : ℕ) :=
  Prod.map (rescan U ω j) (rescan U ω j)

include A in
theorem reframe_preserves (j k : ℕ) :
    MeasurePreserving (reframe U ω j) (seen U ω (j+1) k) (seen U ω j k) := by
  have ho := A.obs_mp (j+1) k
  have hm : Measurable (reframe U ω j) := (A.mrescan j).prodMap (A.mrescan j)
  have he : reframe U ω j ∘ observe U ω (j+1) k =ᵐ[μ.prod μ] observe U ω j k := by
    filter_upwards [square_full,(toss_mp (R₀:=U.docket) (U.normalized ω) k).quasiMeasurePreserving.ae
      square_full] with p hp hk
    exact Prod.ext (A.rescan_scan j hp) (A.rescan_scan j hk)
  refine ⟨hm,?_⟩
  rw [← ho.map_eq,Measure.map_map hm ho.measurable,Measure.map_congr he]
  exact (A.obs_mp j k).map_eq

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

variable {v : U.states ω}

variable {L : ProbabilityMeasure Graph}

theorem carried (h : U.Link u.val v.val) (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hb' : Tendsto (fun j ↦ U.cell ω (b j+1)) atTop (𝓝 v.val))
    (hj : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 J))
    (hl : Tendsto (fun j ↦ seen U ω (b j+1) (k j)) atTop (𝓝 L)) :
    MeasurePreserving (Prod.map (A.unwind u) (A.unwind u)) L J := by
  have hm := A.both (b := fun j ↦ b j+1) (u := v) hb' hl
  exact Weak.carry (T := rescan U ω ∘ b) hl (fun j ↦ A.reframe_preserves (b j) (k j))
    (A.unwind_meas u) (A.approach_rescan h hb) hm.fst hm.snd hj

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

variable {v : U.states ω}

variable {L : ProbabilityMeasure Graph}

theorem on_read {p : Plane} (hp : p ∈ domain U.ch.row v.val.1.1 v.val.1.2) :
    (A.Frame v).read ((A.Frame v).put p.1 p.2) = p := by
  obtain ⟨i,hi,hy⟩ := hp
  exact (A.Frame v).recover hi (by rw [A.roof]; exact hy)

theorem carry_decode (h : Both v L) (u : U.states ω) :
    (A.Frame u).snapBack ∘ Prod.map (A.unwind u) (A.unwind u) =ᵐ[(L : Measure Graph)]
      Route.pairMap (A.Frame u) (A.Frame v) u.val.2.1 ∘ (A.Frame v).snapBack := by
  have hd := ae_restrict_mem (μ := (volume : Measure Plane))
    (domain_meas U.ch.row v.val.1.1 v.val.1.2)
  have he (p : Plane) (hp : p ∈ domain U.ch.row v.val.1.1 v.val.1.2) :
      (A.Frame u).put (A.unwind u p).1 (A.unwind u p).2 =
      Route.unwrap (A.Frame u) (A.Frame v) u.val.2.1 ((A.Frame v).put p.1 p.2) := by
    let z := (A.Frame v).put p.1 p.2
    change _ = (A.Frame u).put (u.val.2.1*((A.Frame v).read z).1)
      (u.val.2.1⁻¹*((A.Frame v).read z).2)
    rw [show (A.Frame v).read z = p from A.on_read hp]
    exact (A.Frame u).put_inside _
  filter_upwards [h.fst.quasiMeasurePreserving.ae hd,h.snd.quasiMeasurePreserving.ae hd]
    with z hx hy
  exact Prod.ext (he _ hx) (he _ hy)

theorem intrinsic_step (h : U.Link u.val v.val) (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hb' : Tendsto (fun j ↦ U.cell ω (b j+1)) atTop (𝓝 v.val))
    (hj : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 J))
    (hl : Tendsto (fun j ↦ seen U ω (b j+1) (k j)) atTop (𝓝 L)) :
    MeasurePreserving (Route.pairMap (A.Frame u) (A.Frame v) u.val.2.1)
      (A.intrinsic v L) (A.intrinsic u J) := by
  have hf := ((A.returns h).pair_emb (A.Frame u) (A.Frame v)).measurable
  have hm := A.both (b := fun j ↦ b j+1) (u := v) hb' hl
  have hc := A.carried h hb hb' hj hl
  refine ⟨hf,?_⟩
  rw [intrinsic,Measure.map_map hf (A.Frame v).mdecode,Measure.map_congr (A.carry_decode hm u).symm,
    ← Measure.map_map (A.Frame u).mdecode hc.measurable,hc.map_eq]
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



variable {k : ℕ → ℕ} {J : ProbabilityMeasure Graph}


def enclosure (δ : ℝ) : Set Picture :=
  (boxPlane δ ×ˢ boxPlane δ) ×ˢ (Icc 0 1 ×ˢ Icc 0 1)

theorem enclosure_compact : IsCompact (enclosure δ) :=
  (compact_plane.prod compact_plane).prod (isCompact_Icc.prod isCompact_Icc)

include A in
theorem record_bounded (j k : ℕ) :
    ∀ᵐ p ∂(recordLaw U ω j k : Measure Picture), p ∈ enclosure δ := by
  rw [← (A.record_mp j k).map_eq]
  refine (ae_map_iff (A.record_mp j k).measurable.aemeasurable enclosure_compact.measurableSet).mpr ?_
  have h (p : Plane) (hp : p ∈ squareUnit) :
      (U.stage ω j).scan p ∈ boxPlane δ :=
    A.bounded_domain _ ((U.stage ω j).scan_valid (U.normalized ω) (A.scale_pos _) hp)
  filter_upwards [square_full,(toss_mp (R₀:=U.docket) (U.normalized ω) k).quasiMeasurePreserving.ae
    square_full] with p hp hk
  exact ⟨⟨h _ hp,h _ hk⟩,Ico_subset_Icc_self hp.1,Ico_subset_Icc_self hk.1⟩

def framesAt (U : Atlas n) (ω : ℕ → Fin U.m) :=
  closure (range (fun r : ℕ × ℕ ↦ recordLaw U ω r.1 r.2))

include A in
theorem frames_compact : IsCompact (framesAt U ω) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  refine ⟨enclosure δ,enclosure_compact,?_⟩
  rintro m ⟨ρ,⟨⟨j,k⟩,rfl⟩,rfl⟩
  exact le_trans (le_of_eq (A.record_bounded j k)) hε.le

end Admitted
end PMix.Lineage.Atlas
end
