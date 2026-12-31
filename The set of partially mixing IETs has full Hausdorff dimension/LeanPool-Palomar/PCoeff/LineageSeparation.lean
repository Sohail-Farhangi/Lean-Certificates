module

public import PCoeff.LineageBox
public import PMix.ChartDisputeLimit
public import PMix.ChartMassLimit
public import PMix.ChartMotion
public import PMix.ChartSeparation

/-! # The quantitative separation alternative for recorded components -/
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



theorem dispute_limit (i : Fin (n+2)) (ht : 0 ≤ t) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    ∀ᵐ p : Plane, ∀ᶠ j in atTop, p ∈ errorAt U ω δ t i (b j) ↔
      p ∈ dispute (A.flow u t) (sliceAt U.ch.row u.val.1.1 i (δ/6)) ∩ domain U.ch.row u.val.1.1 (A.Frame u).r := by
  let K := (A.Frame u).field
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 (A.Frame u).w) := hb.fst_nhds.fst_nhds
  have hr : Tendsto (U.rAt ω ∘ b) atTop (𝓝 (A.Frame u).r) := by rw [A.roof]; exact hb.fst_nhds.snd_nhds
  filter_upwards [generic_plane K 0,generic_plane K (-(δ/6)),generic_plane K t,
    generic_plane K (t+(-(δ/6)))] with p ⟨hu,hv⟩ ⟨_,hd⟩ ⟨_,htv⟩ ⟨_,htd⟩
  rw [add_zero] at hv
  rw [← add_assoc] at htd
  have hz : Tendsto (fun _ : ℕ ↦ p) atTop (𝓝 p) := tendsto_const_nhds
  have hd' := fixed_domain (A.Frame u) hw hr hz hu hv
  by_cases hp : p ∈ domain U.ch.row u.val.1.1 (A.Frame u).r
  · have hy : 0 ≤ p.2 := by obtain ⟨_,_,hy⟩ := hp; exact hy.1
    obtain ⟨hx,he,hf⟩ := A.flow_limit ht hbig hb hz hp hu htv (.of_forall fun _ ↦ hy)
    have hy₁ := A.away_ends (u := u) (p := p) (s := p.2)
      (by rw [sub_self]; exact K.zero_mem) hv hd
    have hy₂ := A.away_ends (u := u) (p := A.flow u t p) he htv htd
    filter_upwards [hd',A.slice_limit i hbig hb hz hu hy₁.1 hy₁.2,
      A.slice_limit i hbig hb hf hx hy₂.1 hy₂.2] with j hj ha hc
    exact and_congr (not_congr (iff_congr ha hc)) hj
  filter_upwards [hd'] with j hj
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



theorem mass_limit (i : Fin (n+2)) (ht : 0 ≤ t) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    Tendsto (fun j ↦ μ.real (Cuts.failAt (exchange U.docket.π (U.docket.strip (U.parameter ω)))
        (Motion.flag (A.chain.blockSet (b j) i (delay U ω (δ/6) (b j)))) (delay U ω t (b j))))
      atTop (𝓝 ((A.Frame u).area.real ((A.Frame u).fault (A.target u i) t))) := by
  rw [← A.limit_mass]
  have h := area_limit (M := volume) (Z := boxPlane δ) compact_plane.measurableSet
    compact_plane.measure_lt_top.ne (fun j ↦ A.error_meas t i (b j))
    ((dispute_meas (A.flow_meas u t) (slice_meas U.ch.row u.val.1.1 i (δ/6))).inter
      (domain_meas U.ch.row u.val.1.1 (A.Frame u).r))
    (fun j ↦ inter_subset_right.trans (A.bounded_domain (b j)))
    (A.dispute_limit i ht hbig hb)
  exact h.congr' ((hbig.eventually A.delay_fits).mono fun j hj ↦ A.finite_mass t i hj)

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



theorem layer_motion :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (u : U.states ω) (i : Fin (n+2)),
      MeasurableSet (A.target u i) ∧ (A.Frame u).Layer (A.target u i) ∧
      ∀ᶠ t : ℝ in atTop, 2*ε < (A.Frame u).area.real ((A.Frame u).fault (A.target u i) t) := by
  obtain ⟨ε,R,he,hr,h⟩ := A.chain.blocks_move
  refine ⟨ε/4,by positivity,fun u i ↦
    ⟨(slice_meas U.ch.row _ _ _).preimage (A.Frame u).read_meas,layer_slice (A.Frame u),?_⟩⟩
  have hs : MapClusterPt u.val atTop (U.cell ω) := u.property
  obtain ⟨b,hb,hc⟩ := hs.tendsto_subseq
  filter_upwards [eventually_gt_atTop R] with t ht
  have ht' := (hr.trans ht).le
  have hm := A.mass_limit (u := u) i ht' hb.tendsto_atTop hc
  refine lt_of_lt_of_le (b := ε) (by linarith) (ge_of_tendsto hm ?_)
  filter_upwards [hb.tendsto_atTop.eventually h,hb.tendsto_atTop.eventually A.delay_fits,
    hb.tendsto_atTop.eventually ((A.delay_limit ht').eventually (Ioi_mem_nhds ht))]
    with j hj hf hq
  have hq' : R < (U.scaleAt ω (b j))⁻¹ * (delay U ω t (b j) : ℝ) := hq
  rw [lt_inv_mul_iff₀ (A.scale_pos (b j)),mul_comm] at hq'
  exact (hj _ hf i _ hq'.le).le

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
variable {g : X → U.states ω} {p : X → Graph}

variable [StandardBorelSpace X] [Nonempty X] {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {w : X → Y}
    {I : Type*} {T : I → X → X} {R : ℤ → X → X}
    (H : Components.Frame μ T w R) [Countable I] [MeasurableEq Y]

theorem separated_recording {τ : I → X → ℝ} (L : A.Recording μ w R T g p τ) :
    ∃ b > 0, ∀ᵐ x ∂μ,
      let C := A.Frame (g x)
      let ν := A.sampled g p H.kernel x
      A.Joining (g x) ν ∧ ((∀ᵐ q ∂ν, q.1 = q.2) ∨
        ∀ i : Fin (n+2), b < ν.real (C.clash (A.target (g x) i))) := by
  obtain ⟨ε,he,h⟩ := A.layer_motion
  obtain ⟨b,hb,hb'⟩ := A.isolated_recording H L he
  refine ⟨b,hb,?_⟩
  filter_upwards [hb'] with x hx
  refine ⟨hx.1,hx.2.imp_right fun h' i ↦ ?_⟩
  obtain ⟨hm,hl,ht⟩ := h (g x) i
  exact h' _ hm hl ht

end Admitted
end PMix.Lineage.Atlas
end
