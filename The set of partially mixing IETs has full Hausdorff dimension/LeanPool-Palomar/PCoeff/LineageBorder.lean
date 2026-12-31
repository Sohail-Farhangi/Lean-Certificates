module

public import PCoeff.LineageSeparation
public import PCoeff.LineageReverse
public import PCoeff.LineageAccess
public import PMix.BorderChart
public import PMix.BorderUse
public import PMix.AccessUniform
public import PMix.DepthSupply
public import PMix.DepthAvailable

/-! # Controlling the boundary layers and supplying displaced tests -/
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



open PMix.Reversal.Border

def margin (u : U.states ω) (δ L : ℝ) : Set Plane :=
  ⋃ i, rim (position U.ch.row.top u.val.1.1 i)
    (u.val.1.1 i) (u.val.1.2 i) δ⁻¹ (δ/6) L

theorem compact_margin (u : U.states ω) (δ L : ℝ) : IsCompact (margin u δ L) :=
  isCompact_iUnion fun _ ↦ compact_rim _ _ _ _ _ _

def boundary (u : U.states ω) (L : ℝ) := (A.Frame u).read ⁻¹' margin u δ L

theorem mboundary (u : U.states ω) (L : ℝ) : MeasurableSet (A.boundary u L) :=
  (compact_margin u δ L).measurableSet.preimage (A.Frame u).read_meas

def expense (n : ℕ) (δ : ℝ) := ((n:ℝ)+2)*(4+8*δ⁻¹)

theorem boundary_bound (u : U.states ω) {L : ℝ} (hl : 0 < L) :
    (A.Frame u).area.real (A.boundary u L) ≤ expense n δ * L := by
  rw [measureReal_def,(A.Frame u).area_apply]
  refine (measureReal_mono (image_preimage_subset _ _)
    (compact_margin u δ L).measure_lt_top.ne).trans ?_
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ ↦
    rim_bound hl (inv_pos.mpr A.reg.rich.pos) _ _ _ _).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    expense,mul_assoc]
  exact le_of_eq (by ring)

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



theorem target_iff (u : U.states ω) (x : (A.Frame u).Points) (i : Fin (n+2)) :
    x ∈ A.target u i ↔ (A.Frame u).label x = i ∧ (A.Frame u).ht x < δ/6 := by
  have hv := U.docket.sound
  constructor
  · exact fun hp ↦ ⟨piece_unique (A.Frame u).pos ((A.Frame u).in_piece x) hp.1
      (hv.2.2 _).1 (hv.2.2 _).1,hp.2.2⟩
  rintro ⟨rfl,h⟩
  exact ⟨(A.Frame u).in_piece x,((A.Frame u).ht_in x).1,h⟩

theorem clear_of_close (u : U.states ω) {x y : (A.Frame u).Points} {L : ℝ}
    (hx : x ∉ A.boundary u L)
    (hd : dist ((A.Frame u).read x) ((A.Frame u).read y) < L) :
    (A.Frame u).label x = (A.Frame u).label y ∧
    x ∉ (A.Frame u).collar L ∧ y ∉ (A.Frame u).collar L ∧
    ∀ i, x ∈ A.target u i ↔ y ∈ A.target u i := by
  let i := (A.Frame u).label x
  have hi := (A.Frame u).in_piece x
  have hm := PMix.Reversal.Border.clear (p := (A.Frame u).read x) (q := (A.Frame u).read y)
    (W := δ⁻¹) (y := δ/6) (r := u.val.1.2 i) hi (by rw [← A.roof]; exact (A.Frame u).ht_in x)
    ((A.bounds u).1.1.2 i) ((A.bounds u).1.2.2 i)
    (fun h ↦ hx (show (A.Frame u).read x ∈ margin u δ L from mem_iUnion.mpr ⟨i,h⟩)) hd
  have hv := U.docket.sound
  have he : (A.Frame u).label x = (A.Frame u).label y :=
    piece_unique (A.Frame u).pos (i := i) hm.1 ((A.Frame u).in_piece y)
      (hv.2.2 _).1 (hv.2.2 _).1
  refine ⟨he,?_,?_,?_⟩
  · change ¬ _ < _
    rw [A.roof]
    exact not_lt.mpr hm.2.1
  · change ¬ _ < _
    rw [← he,A.roof]
    exact not_lt.mpr hm.2.2.1
  intro j
  rw [A.target_iff,A.target_iff,he]
  exact and_congr_right fun _ ↦ hm.2.2.2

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



theorem uniform_motion :
    ∃ ε R : ℝ, 0 < ε ∧ 0 < R ∧ ∀ (u : U.states ω) (i : Fin (n+2)),
      MeasurableSet (A.target u i) ∧ (A.Frame u).Layer (A.target u i) ∧
      ∀ t : ℝ, R < t → 2*ε < (A.Frame u).area.real ((A.Frame u).fault (A.target u i) t) := by
  obtain ⟨ε,R,he,hr,h⟩ := A.chain.blocks_move
  refine ⟨ε/4,R,by positivity,hr,fun u i ↦
    ⟨(slice_meas U.ch.row _ _ _).preimage (A.Frame u).read_meas,layer_slice (A.Frame u),?_⟩⟩
  have hs : MapClusterPt u.val atTop (U.cell ω) := u.property
  obtain ⟨b,hb,hc⟩ := hs.tendsto_subseq
  intro t ht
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
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



def supplied (u v : U.states ω) (c L a k R : ℝ) : Prop :=
  let E := Route.unwrap (A.Frame u) (A.Frame v) c ⁻¹' A.target u 0
  Turn (A.Frame u) (A.Frame v) c ∧
  (A.Frame v).Layer E ∧ (A.Frame v).Displaced E L a k (R*c)

theorem supply {L : ℝ} (hl : 0 < L) :
    ∃ (a k R : ℝ) (d : ℕ), 0 < a ∧ 0 < k ∧ 0 < R ∧ ∀ (P : U.Path ω) (m : ℕ), d ≤ m →
      A.supplied (P.pt 0) (P.pt m) (P.scale m) L a k R := by
  obtain ⟨ε,R,he,hr,hu⟩ := A.uniform_motion
  have hδ := A.reg.rich.pos
  have hb : 0 < D.B := zero_lt_two.trans_le D.two
  have ht : Tendsto (fun j : ℕ ↦ ((2:ℝ)⁻¹)^j * (2*D.B+1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹)
      (by positivity) (by norm_num)).mul_const (2*D.B+1)
  obtain ⟨d,hd⟩ := (ht.eventually (gt_mem_nhds hl)).exists
  let k := (D.B⁻¹)^d*(ε*δ)/4
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k,k,R,d,hk,hk,hr,?_⟩
  intro P m hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨hm,hh,h⟩ := hu (P.pt 0) 0
  exact ⟨P.from_start A _,(P.from_start A _).back_layer _ _ hh,
    P.fill_at A hm hh he hr h d hd.le (by unfold k; linarith)
      (by unfold k at *; linarith) j⟩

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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

open PMix.Isolation
variable {t L ε k R a : ℝ} {i j : ℕ}

def test (i : ℕ) := z.lower A i ⁻¹' A.target (z.state i) 0

theorem available (hl : 0 < L) :
    ∃ a k : ℝ, 0 < a ∧ 0 < k ∧ ∀ (i : ℕ) (γ : ℝ), 0 < γ → ∀ᶠ b in atTop,
      ∃ E : Set (z.C A i).Points, (z.C A i).Layer E ∧
        (z.C A i).Displaced E L a k γ ∧ z.lower A i ⁻¹' E = z.test A b := by
  obtain ⟨a,k,R,d,ha,hk,hR,h⟩ := A.supply hl
  refine ⟨a,k,ha,hk,fun i γ hγ ↦ ?_⟩
  have hv := (z.scale_limit A).const_mul R
  rw [mul_zero] at hv
  filter_upwards [eventually_ge_atTop (d+i),hv.eventually
    (gt_mem_nhds (mul_pos hγ (z.down A i).pos))] with b hb hr
  let P := z.forward A b
  let c := P.scale (b-i)
  have he : z.scale b = c * z.scale i := z.along_scale A b (b-i) i (by omega)
  have hc : R*c < γ := by
    rw [← mul_lt_mul_iff_left₀ (z.down A i).pos,mul_assoc,← he]
    exact hr
  have hf := h P (b-i) (by omega)
  have h₀ : P.pt 0 = z.state b := z.along A b 0 b (by omega)
  have h₁ : P.pt (b-i) = z.state i := z.along A b (b-i) i (by omega)
  rw [h₀,h₁] at hf
  obtain ⟨F,hE,hD⟩ := hf
  refine ⟨_,hE,fun j u v h₁ h₂ h₃ h₄ h₅ ↦ hD j u v h₁ h₂ h₃ h₄ (hc.trans h₅),?_⟩
  ext p
  change Route.unwrap (z.C A b) (z.C A i) c (z.lower A i p) ∈ A.target (z.state b) 0 ↔
    z.lower A b p ∈ A.target (z.state b) 0
  rw [lower,Route.compose _ _ _ F (z.down A i),lower,he]

end Depth
end PMix.Lineage.Atlas
end
