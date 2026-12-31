module

public import PCoeff.LineageTests
public import PCoeff.FabricToken
public import PMix.ProbeSample
public import PMix.ProbeAvoid
public import PMix.ProbeConverge
public import PMix.ProbeDisplacement

/-! # Convergence of displacement on boundary-null layers -/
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



variable {S : Set (Fin (n+2) × ℝ)} {k : ℕ → ℕ}
open PMix.Motion

theorem sample_limit {z : ℕ → Plane} (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hz : Tendsto z atTop (𝓝 p))
    (hp : p ∈ domain U.ch.row u.val.1.1 u.val.1.2)
    (hu : p.1 ∉ (A.Frame u).field) (hv : p.2 ∉ (A.Frame u).field)
    (hs : (A.Frame u).tokenP p ∉ frontier S) :
    ∀ᶠ j in atTop, z j ∈ A.sampleAt (b j) S ↔ (A.Frame u).tokenP p ∈ S := by
  let C := A.Frame u
  let B := (A.Frame u)
  let a := C.put p.1 p.2
  have he : C.read a = p := by
    obtain ⟨i,hi,hy⟩ := hp
    exact C.recover hi (by rw [show C.r = u.val.1.2 from A.roof u]; exact hy)
  have h₁ : p.1 ∈ piece U.ch.row.top B.w (C.label a) := by
    rw [← he]; exact C.in_piece a
  have hy : p.2 ∈ Ico 0 (B.r (C.label a)) := by
    rw [← he]; exact C.ht_in a
  have hh : (A.Frame u).tokenP p = (C.label a,p.2) :=
    by
      have hv : C.ht a = p.2 := congrArg Prod.snd he
      exact Prod.ext rfl hv
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 B.w) := hb.fst_nhds.fst_nhds
  have hr : Tendsto (U.rAt ω ∘ b) atTop (𝓝 B.r) := by rw [show B.r = u.val.1.2 from A.roof u]; exact hb.fst_nhds.snd_nhds
  have h0 : p.2 ≠ 0 := fun he' ↦ hv (he'.symm ▸ (A.Frame u).field.zero_mem)
  have h₂ := fixed_Ico tendsto_const_nhds (tendsto_pi_nhds.mp hr (C.label a))
    hz.snd_nhds h0 hy.2.ne
  have h₃ := lower_tendsto (A.scale_top.comp hbig) hz.snd_nhds
    (hy.1.lt_of_ne (Ne.symm h0))
  rw [hh] at hs ⊢
  filter_upwards [fixed_piece C hw hz.fst_nhds hu (C.label a),h₂,
    fixed_event hs (tendsto_const_nhds.prodMk_nhds h₃)] with j hj kj lj
  exact (A.chain.hits_source (S:=S) (p:=b j) (z:=z j) (hj.mpr h₁) (kj.mpr hy)).trans lj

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



variable {S : Set (Fin (n+2) × ℝ)} {k : ℕ → ℕ}
open PMix.Motion

theorem token_mass (u : U.states ω) (t : ℝ) (hs : MeasurableSet S) :
    volume.real (dispute (A.flow u t) ((A.Frame u).tokenP ⁻¹' S) ∩
      domain U.ch.row u.val.1.1 u.val.1.2) =
      (A.Frame u).area.real ((A.Frame u).fault ((A.Frame u).token ⁻¹' S) t) := by
  rw [← A.roof]
  apply scan_loss (E := (A.Frame u).token ⁻¹' S) (read_area (A.Frame u))
    (A.flow_meas u t) (hs.preimage (A.Frame u).mtokenP) ((A.Frame u).v_area t) _
    (Eventually.of_forall (A.flow_read u t))
  exact Eventually.of_forall fun a ↦ by simp only [mem_preimage,(A.Frame u).token_read]

theorem token_avoid (t : ℝ)
    (hs : ((A.Frame u).area.map (A.Frame u).token) (frontier S) = 0) :
    ∀ᵐ p : Plane, p ∈ domain U.ch.row u.val.1.1 u.val.1.2 →
      (A.Frame u).tokenP p ∉ frontier S ∧ (A.Frame u).tokenP (A.flow u t p) ∉ frontier S := by
  let C := A.Frame u
  have hm : MeasurableSet (frontier S) := isClosed_frontier.measurableSet
  have h : ∀ᵐ a ∂C.area, C.token a ∉ frontier S := by
    rw [Measure.map_apply C.mtoken hm] at hs
    rw [ae_iff]
    simp only [not_not]
    exact hs
  apply (ae_restrict_iff' (domain_meas U.ch.row _ _)).mp
  rw [← A.roof]
  change ∀ᵐ p ∂volume.restrict (domain C.row C.w C.r), _
  rw [← (read_area C).map_eq]
  refine (ae_map_iff C.read_meas.aemeasurable
    ((hm.preimage C.mtokenP).compl.inter
      (hm.preimage (C.mtokenP.comp (A.flow_meas u t))).compl)).mpr ?_
  filter_upwards [h,(C.v_area t).quasiMeasurePreserving.ae h] with a ha hb
  simp only [mem_compl_iff,mem_preimage,Function.comp_apply]
  rw [A.flow_read u t a,C.token_read,C.token_read]
  exact ⟨ha,hb⟩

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



variable {S : Set (Fin (n+2) × ℝ)} {k : ℕ → ℕ}
open PMix.Motion

theorem break_limit (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (ht : 0 ≤ t) (hk : Tendsto (fun j ↦ (U.scaleAt ω (b j))⁻¹*(k j:ℝ)) atTop (𝓝 t))
    (hs : ((A.Frame u).area.map (A.Frame u).token) (frontier S) = 0) :
    ∀ᵐ p : Plane, ∀ᶠ j in atTop, p ∈ A.breakAt (b j) (k j) S ↔
      p ∈ dispute (A.flow u t) ((A.Frame u).tokenP ⁻¹' S) ∩ domain U.ch.row u.val.1.1 u.val.1.2 := by
  let K := (A.Frame u).field
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 (A.Frame u).w) := hb.fst_nhds.fst_nhds
  have hr : Tendsto (U.rAt ω ∘ b) atTop (𝓝 (A.Frame u).r) := by rw [A.roof]; exact hb.fst_nhds.snd_nhds
  filter_upwards [generic_plane K 0,generic_plane K t,A.token_avoid t hs] with p
    ⟨hu,hv⟩ ⟨_,htv⟩ hs'
  rw [add_zero] at hv
  have hz : Tendsto (fun _ : ℕ ↦ p) atTop (𝓝 p) := tendsto_const_nhds
  have hd := fixed_domain (A.Frame u) hw hr hz hu hv
  rw [A.roof] at hd
  by_cases hp : p ∈ domain U.ch.row u.val.1.1 u.val.1.2
  · have hy : 0 ≤ p.2 := by obtain ⟨_,_,hy⟩ := hp; exact hy.1
    obtain ⟨hx,he,hf⟩ := A.actualFlow_limit ht hk hb hz hp hu htv (.of_forall fun _ ↦ hy)
    have hn : (A.flow u t p).2 ∉ K := by
      intro h
      exact htv (by simpa using K.sub_mem h he)
    have hq : A.flow u t p ∈ domain U.ch.row u.val.1.1 u.val.1.2 := by rw [← A.roof]; exact read_domain (A.Frame u) _
    filter_upwards [hd,A.sample_limit hbig hb hz hp hu hv (hs' hp).1,
      A.sample_limit hbig hb hf hq hx hn (hs' hp).2] with j hj ha hc
    exact and_congr (not_congr (iff_congr ha hc)) hj
  filter_upwards [hd] with j hj
  exact iff_of_false (fun h ↦ hp (hj.mp h.2)) (fun h ↦ hp h.2)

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



variable {S : Set (Fin (n+2) × ℝ)} {k : ℕ → ℕ}
open PMix.Motion

theorem hit_displacement (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (ht : 0 ≤ t) (hk : Tendsto (fun j ↦ (U.scaleAt ω (b j))⁻¹*(k j:ℝ)) atTop (𝓝 t))
    (hm : MeasurableSet S) (hs : ((A.Frame u).area.map (A.Frame u).token) (frontier S) = 0) :
    Tendsto (fun j ↦ moves (exchange U.docket.π (U.docket.strip (U.parameter ω)))
      (A.chain.hits (b j) S) (k j)) atTop
      (𝓝 ((A.Frame u).area.real ((A.Frame u).fault ((A.Frame u).token ⁻¹' S) t))) := by
  rw [← A.token_mass u t hm]
  have h := area_limit (M := volume) (Z := boxPlane δ) compact_plane.measurableSet
    compact_plane.measure_lt_top.ne (fun j ↦ A.mbreak (S:=S) (b j) (k j))
    ((dispute_meas (A.flow_meas u t) (hm.preimage (A.Frame u).mtokenP)).inter
      (domain_meas U.ch.row u.val.1.1 u.val.1.2))
    (fun j ↦ inter_subset_right.trans (A.bounded_domain (b j)))
    (A.break_limit hbig hb ht hk hs)
  exact h.congr (fun j ↦ A.break_mass _ _)

end Admitted
end PMix.Lineage.Atlas
end
