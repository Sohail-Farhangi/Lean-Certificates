module

public import PCoeff.LineageContinuity
public import PMix.ProbeShort
public import PMix.ProbeLate
public import PMix.ProbeFull

/-! # Propagation of a displacement bound to all large times -/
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

theorem samples_short {ε : ℝ} (he : 0 < ε) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hm : MeasurableSet S)
    (hs : ((A.Frame u).area.map (A.Frame u).token) (frontier S) = 0) :
    ∃ F > 0, ∀ᶠ j in atTop, ∀ i < ⌈F*U.scaleAt ω (b j)⌉₊,
      moves (exchange U.docket.π (U.docket.strip (U.parameter ω))) (A.chain.hits (b j) S) i ≤ ε := by
  apply short_window (s:=fun j ↦ U.scaleAt ω (b j)) he (fun j ↦ A.scale_pos _)
  intro m k htop hk
  have hf : (A.Frame u).fault ((A.Frame u).token ⁻¹' S) 0 = ∅ := by
    ext a
    simp [Sheet.fault,(A.Frame u).V.zero]
  have h := A.hit_displacement (b:=b ∘ m) (k:=k) (hbig.comp htop) (hb.comp htop)
    le_rfl hk hm hs
  rw [hf,measureReal_empty] at h
  exact h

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

theorem token_motion {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ (u : U.states ω) (S : Set (Fin (n+2) × ℝ)), MeasurableSet S →
      ((A.Frame u).area.map (A.Frame u).token) (frontier S) = 0 →
      ∀ s : ℝ, 0 ≤ s →
      (4*ε)^2 < (A.Frame u).area.real ((A.Frame u).fault ((A.Frame u).token ⁻¹' S) s) →
      ∀ᶠ t : ℝ in atTop, d ≤ (A.Frame u).area.real
        ((A.Frame u).fault ((A.Frame u).token ⁻¹' S) t) := by
  obtain ⟨d,hd,h⟩ := A.chain.probe_moves he
  refine ⟨d,hd,?_⟩
  intro u S hm hs s hs₀ hw
  have hu : MapClusterPt u.val atTop (U.cell ω) := u.property
  obtain ⟨b,hb,hc⟩ := hu.tendsto_subseq
  have ht := hb.tendsto_atTop
  obtain ⟨F,hF,hf⟩ := A.samples_short (sq_pos_of_pos he) ht hc hm hs
  obtain ⟨R,hR,hq⟩ := h F (s+1) hF (by positivity)
  have hv := A.hit_displacement (k:=delay U ω s ∘ b) ht hc hs₀
    ((A.delay_limit hs₀).comp ht) hm hs
  filter_upwards [eventually_gt_atTop R] with t ht'
  have h₀ := (hR.trans ht').le
  have hl := A.hit_displacement (k:=delay U ω t ∘ b) ht hc h₀
    ((A.delay_limit h₀).comp ht) hm hs
  refine ge_of_tendsto hl ?_
  filter_upwards [ht.eventually hq,hf,hv.eventually (Ioi_mem_nhds hw),
    ht.eventually ((A.delay_limit h₀).eventually (Ioi_mem_nhds ht'))]
    with j hj hf' hw' hq'
  have hk : R < (U.scaleAt ω (b j))⁻¹ * (delay U ω t (b j) : ℝ) := hq'
  rw [lt_inv_mul_iff₀ (A.scale_pos (b j)),mul_comm] at hk
  have hg : (delay U ω s (b j):ℝ) ≤ (s+1)*U.scaleAt ω (b j) :=
    (Nat.floor_le (mul_nonneg hs₀ (A.scale_pos _).le)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (A.scale_pos _).le)
  exact (hj _ (A.chain.hits_inside _ S) (A.chain.hits_meas _ _)
    (A.chain.hits_name _ _) _ _ (Nat.le_ceil _) hg hw' hf' _ hk.le).le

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



theorem limit_motion {e : ℝ} (he : 0 < e) :
    ∃ d > 0, ∀ (u : U.states ω) (E : Set (A.Frame u).Points), MeasurableSet E →
      (A.Frame u).Layer E → ∀ s : ℝ, 0 ≤ s →
      e < (A.Frame u).area.real ((A.Frame u).fault E s) →
      ∀ᶠ t : ℝ in atTop, 2*d < (A.Frame u).area.real ((A.Frame u).fault E t) := by
  let ε := Real.sqrt (e/2) / 4
  have he' : 0 < ε := by unfold ε; positivity
  have heq : (4*ε)^2 = e/2 := by
    rw [show 4*ε = Real.sqrt (e/2) by unfold ε; ring,Real.sq_sqrt (by positivity)]
  obtain ⟨d,hd,h⟩ := A.token_motion he'
  refine ⟨d/4,by positivity,?_⟩
  intro u E hm hl s hs hw
  let C := A.Frame u
  have : IsProbabilityMeasure C.area := A.probability u
  obtain ⟨S,hS,hf,h₁,h₂⟩ := C.approx_token hl hm
    (show 0 < min e d / 8 by positivity)
  let F := C.token ⁻¹' S
  have hF : MeasurableSet F := hS.preimage C.mtoken
  have hi : MeasurePreserving id C.area C.area := MeasurePreserving.id _
  have hv : (4*ε)^2 < C.area.real (C.fault F s) := by
    have ha : C.area.real (C.fault E s) ≤ C.area.real (C.fault F s) +
        2*(C.area.real (E \ F) + C.area.real (F \ E)) := compare_clash hi (C.v_area s) hm hF
    rw [heq]
    linarith only [ha,hw,h₁,h₂,min_le_left e d]
  filter_upwards [h u S hS hf s hs hv] with t ht
  have hb : C.area.real (C.fault F t) ≤ C.area.real (C.fault E t) +
      2*(C.area.real (F \ E) + C.area.real (E \ F)) := compare_clash hi (C.v_area t) hF hm
  linarith only [ht,hb,h₁,h₂,min_le_right e d]

end Admitted
end PMix.Lineage.Atlas
end
