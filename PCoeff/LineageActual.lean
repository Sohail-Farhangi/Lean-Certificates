module

public import PCoeff.LineageRecord
public import PCoeff.LineageRanks
public import PCoeff.LineageProbeMotion
public import PMix.ActualFlow
public import PMix.ProbeBreak
public import PMix.CountNow

/-! # Finite-time flows and the first counting representative -/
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
def actualFlow (U : Atlas n) (ω : ℕ → Fin U.m) (j k : ℕ) (p : Plane) :=
  (U.stage ω j).scan (toss U.docket (U.parameter ω) k
    (source U.docket (U.parameter ω) (U.scaleAt ω j) p))

theorem actualFlow_limit {z : ℕ → Plane} (ht : 0 ≤ t) (hk : Tendsto (fun j ↦ (U.scaleAt ω (b j))⁻¹*(k j:ℝ)) atTop (𝓝 t))
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hz : Tendsto z atTop (𝓝 p))
    (hp : p ∈ domain U.ch.row u.val.1.1 u.val.1.2)
    (hu : p.1 ∉ (A.Frame u).field) (hv : p.2+t ∉ (A.Frame u).field)
    (hz' : ∀ᶠ j in atTop, 0 ≤ (z j).2) :
    (A.flow u t p).1 ∉ (A.Frame u).field ∧
    (A.flow u t p).2 - (p.2+t) ∈ (A.Frame u).field ∧
    Tendsto (fun j ↦ actualFlow U ω (b j) (k j) (z j)) atTop (𝓝 (A.flow u t p)) := by
  obtain ⟨i,hi,hy⟩ := hp
  have h := U.docket.sound
  have hx : p.1 ∈ base u.val.1.1 :=
    piece_subset_base h.1 (fun j ↦ (h.2.2 j).1) (A.Frame u).pos i hi
  have hs := hz.fst_nhds.prodMk_nhds (hz.snd_nhds.add hk)
  have hm := A.scan_limit (p := (p.1,p.2+t)) hb hs hx (add_nonneg hy.1 ht) hu hv
  unfold flow
  rw [(A.Frame u).up]
  refine ⟨hm.1,hm.2.1,hm.2.2.congr' ?_⟩
  filter_upwards [hz'] with j hj
  exact congrArg (U.stage ω (b j)).scan (source_shift (R₀:=U.docket) (x := U.parameter ω)
    (z j).1 (A.scale_pos (b j)) hj (k j))

theorem flow_approach (ht : 0 ≤ t) (hk : Tendsto (fun j ↦ (U.scaleAt ω (b j))⁻¹*(k j:ℝ)) atTop (𝓝 t))
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    ∀ᵐ p ∂volume.restrict (domain U.ch.row u.val.1.1 u.val.1.2),
      Weak.Approaches (fun j ↦ actualFlow U ω (b j) (k j)) (A.flow u t) p := by
  filter_upwards [ae_restrict_mem (domain_meas U.ch.row _ _),
    ae_restrict_of_ae (generic_plane (A.Frame u).field t),
    ae_restrict_of_ae (generic_plane (A.Frame u).field 0)] with p hp hh hz
  have hy : 0 ≤ p.2 := by obtain ⟨_,_,h⟩ := hp; exact h.1
  have h0 : 0 < p.2 := hy.lt_of_ne fun he ↦ hz.2 (by rw [← he,add_zero]; exact
    (A.Frame u).field.zero_mem)
  apply Weak.by_seq
  intro a ha z h
  exact (A.actualFlow_limit (b := b ∘ a) (k := k ∘ a) ht (hk.comp ha) (hb.comp ha) h hp hh.1 hh.2
    (h.snd_nhds.eventually (Ici_mem_nhds h0))).2.2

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

def sampleAt (j : ℕ) (S : Set (Fin (n+2) × ℝ)) :=
  source U.docket (U.parameter ω) (U.scaleAt ω j) ⁻¹' (Prod.fst ⁻¹' A.chain.hits j S)

def breakAt (j k : ℕ) (S : Set (Fin (n+2) × ℝ)) :=
  dispute (actualFlow U ω j k) (A.sampleAt j S) ∩ domain U.ch.row (U.wAt ω j) (U.rAt ω j)

theorem msampleAt (j : ℕ) : MeasurableSet (A.sampleAt j S) :=
  ((A.chain.hits_meas j S).preimage measurable_fst).preimage (msource _)

include A in
theorem mactualFlow (j k : ℕ) : Measurable (actualFlow U ω j k) :=
  ((U.stage ω j).scan_area (U.normalized ω) (A.scale_pos j)).measurable.comp
    ((toss_mp (R₀:=U.docket) (U.normalized ω) k).measurable.comp (msource _))

theorem mbreak (j k : ℕ) : MeasurableSet (A.breakAt j k S) :=
  (dispute_meas (A.mactualFlow j k) (A.msampleAt j)).inter (domain_meas U.ch.row _ _)

theorem break_mass (j k : ℕ) :
    volume.real (A.breakAt j k S) =
      moves (exchange U.docket.π (U.docket.strip (U.parameter ω))) (A.chain.hits j S) k := by
  unfold moves
  rw [← toss_dispute (R₀:=U.docket)]
  apply scan_loss ((U.stage ω j).scan_area (U.normalized ω) (A.scale_pos j))
    (A.mactualFlow j k) (A.msampleAt j) (toss_mp (R₀:=U.docket) (U.normalized ω) _)
  · filter_upwards [square_full] with p hp
    unfold sampleAt scaleAt roofAt
    simp only [mem_preimage,(U.stage ω j).source_scan (U.normalized ω) (A.scale_pos j) hp]
  filter_upwards [square_full] with p hp
  unfold actualFlow scaleAt roofAt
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



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


def tallyNow (U : Atlas n) (ω : ℕ → Fin U.m) (j k : ℕ) (p : Plane) :=
  Twist.first (U.rAt ω j) (p.2 + (U.scaleAt ω j)⁻¹*k - (actualFlow U ω j k p).2)

include A in
theorem mtallyNow (j k : ℕ) : Measurable (tallyNow U ω j k) :=
  (mfirst _).comp ((measurable_snd.add measurable_const).sub (A.mactualFlow j k).snd)

include A in
theorem ticks_now {j k : ℕ} {q : Plane} {l : List (Fin (n+2))}
    (hy : 0 ≤ p.2)
    (h : Trail U.ch.row (U.wAt ω j) (U.rAt ω j) (p.1,p.2+(U.scaleAt ω j)⁻¹*k) l q) :
    coord (U.rAt ω j) (tally l) = p.2+(U.scaleAt ω j)⁻¹*k - (actualFlow U ω j k p).2 := by
  have hc : actualFlow U ω j k p = q := by
    unfold actualFlow
    rw [← source_shift (R₀:=U.docket) p.1 (A.scale_pos j) hy k]
    exact (U.stage ω j).scan_trail (U.normalized ω) (A.scale_pos j) h
  rw [hc,eq_sub_iff_add_eq,add_comm]
  have he := h.time
  rw [ticks_tally] at he
  exact he

include A in
theorem tallyNow_spec {j : ℕ} (k : ℕ) (hp : p ∈ domain U.ch.row (U.wAt ω j) (U.rAt ω j)) :
    coord (U.rAt ω j) (tallyNow U ω j k p) =
      p.2+(U.scaleAt ω j)⁻¹*k - (actualFlow U ω j k p).2 := by
  obtain ⟨i,hi,hy⟩ := hp
  have hw (a) : 0 < U.wAt ω j a := mul_pos (A.scale_pos _) ((U.stage ω j).positive a)
  have hr (a) : δ ≤ U.rAt ω j a := by
    change δ ≤ (U.scaleAt ω j)⁻¹ * U.roofAt ω j a
    rw [le_inv_mul_iff₀ (A.scale_pos _),mul_comm]
    exact (A.reg.at_height _).spread _
  have h := U.docket.sound
  have hx : p.1 ∈ base (U.wAt ω j) :=
    piece_subset_base h.1 (fun a ↦ (h.2.2 a).1) hw i hi
  obtain ⟨l,q,hq⟩ := trail_exists (p := (p.1,p.2+(U.scaleAt ω j)⁻¹*k)) U.docket.sound hw hr A.reg.rich.pos
    hx (add_nonneg hy.1 (mul_nonneg (inv_nonneg.mpr (A.scale_pos j).le) (Nat.cast_nonneg _)))
  exact first_spec ⟨_,A.ticks_now hy.1 hq⟩

end Admitted
end PMix.Lineage.Atlas
end
