module

public import PCoeff.LineageFlow
public import PMix.ChartFinite
public import PMix.ChartBox
public import PMix.ChartSliceLimit

/-! # A common finite box and regularity of the layer tests -/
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



include A in
theorem translate_meas (t : ℝ) (j : ℕ) : Measurable (translate U ω t j) :=
  ((U.stage ω j).scan_area (U.normalized ω) (A.scale_pos j)).measurable.comp
    ((toss_mp (R₀:=U.docket) (U.normalized ω) (delay U ω t j)).measurable.comp (msource _))

def testAt (U : Atlas n) (ω : ℕ → Fin U.m) (δ : ℝ) (i : Fin (n+2)) (j : ℕ) :=
  sliceAt U.ch.row (U.wAt ω j) i ((U.scaleAt ω j)⁻¹ * delay U ω (δ/6) j)

def errorAt (U : Atlas n) (ω : ℕ → Fin U.m) (δ t : ℝ) (i : Fin (n+2)) (j : ℕ) :=
  dispute (translate U ω t j) (testAt U ω δ i j) ∩ domain U.ch.row (U.wAt ω j) (U.rAt ω j)

theorem finite_mass (t : ℝ) (i : Fin (n+2)) {j : ℕ}
    (hj : A.chain.Fits j (delay U ω (δ/6) j)) :
    volume.real (errorAt U ω δ t i j) =
    μ.real (Cuts.failAt (exchange U.docket.π (U.docket.strip (U.parameter ω)))
      (Motion.flag (A.chain.blockSet j i (delay U ω (δ/6) j))) (delay U ω t j)) := by
  rw [← toss_dispute (R₀:=U.docket)]
  apply scan_loss ((U.stage ω j).scan_area (U.normalized ω) (A.scale_pos j))
    (A.translate_meas t j) (slice_meas U.ch.row _ _ _) (toss_mp (R₀:=U.docket) (U.normalized ω) _)
  · filter_upwards [square_full] with p hp
    exact (U.stage ω j).scan_slice (i := i) (U.normalized ω) (A.scale_pos j) hp
      (A.chain.fits_small hj i)
  filter_upwards [square_full] with p hp
  unfold translate scaleAt roofAt
  rw [(U.stage ω j).source_scan (U.normalized ω) (A.scale_pos j) hp]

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



def boxPlane (δ : ℝ) : Set Plane := Icc 0 δ⁻¹ ×ˢ Icc 0 1

theorem compact_plane : IsCompact (boxPlane δ) := isCompact_Icc.prod isCompact_Icc

include A in
theorem bounded_domain (j : ℕ) : domain U.ch.row (U.wAt ω j) (U.rAt ω j) ⊆ boxPlane δ := by
  rintro p ⟨i,hi,hy⟩
  have hw : ∀ k, 0 < U.wAt ω j k := fun k ↦
    mul_pos (A.scale_pos j) ((U.stage ω j).positive k)
  have h := U.docket.sound
  have hx := piece_subset_base h.1 (fun k ↦ (h.2.2 k).1) hw i hi
  have he : total (U.wAt ω j) ≤ δ⁻¹ := by
    rw [wAt,total_smul]
    exact (U.size_mem ω A.reg j).2
  exact ⟨⟨hx.1,hx.2.le.trans he⟩,hy.1,hy.2.le.trans ((U.in_box ω A.reg j).1.2.2 i)⟩

include A in
theorem error_meas (t : ℝ) (i : Fin (n+2)) (j : ℕ) : MeasurableSet (errorAt U ω δ t i j) :=
  (dispute_meas (A.translate_meas t j) (slice_meas U.ch.row _ _ _)).inter (domain_meas U.ch.row _ _)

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



theorem slice_limit {z : ℕ → Plane} (i : Fin (n+2)) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hz : Tendsto z atTop (𝓝 p))
    (hu : p.1 ∉ (A.Frame u).field) (hv : p.2 ≠ 0) (hd : p.2 ≠ δ/6) :
    ∀ᶠ j in atTop, z j ∈ testAt U ω δ i (b j) ↔ p ∈ sliceAt U.ch.row u.val.1.1 i (δ/6) := by
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 (A.Frame u).w) := hb.fst_nhds.fst_nhds
  have ht := (A.delay_limit (show 0 ≤ δ/6 by linarith [A.reg.rich.pos])).comp hbig
  filter_upwards [fixed_piece (A.Frame u) hw hz.fst_nhds hu i,
    fixed_Ico tendsto_const_nhds ht hz.snd_nhds hv hd] with j hx hy
  exact and_congr hx hy

theorem away_ends {s : ℝ} (a : p.2-s ∈ (A.Frame u).field)
    (h : s ∉ (A.Frame u).field) (d : s+(-(δ/6)) ∉ (A.Frame u).field) :
    p.2 ≠ 0 ∧ p.2 ≠ δ/6 := by
  constructor
  · intro he
    rw [he,zero_sub] at a
    exact h (by simpa only [neg_neg] using (A.Frame u).field.neg_mem a)
  intro he
  rw [he] at a
  apply d
  rw [← sub_eq_add_neg,← neg_sub]
  exact (A.Frame u).field.neg_mem a

end Admitted
end PMix.Lineage.Atlas
end
