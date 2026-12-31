module

public import PCoeff.LineageScreen
public import PMix.OffLaw
public import PMix.OffShift
public import PMix.OffApproach
public import PMix.OffClean

/-! # Limiting invariance away from the diagonal -/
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



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}

variable {L : ProbabilityMeasure Picture}
    {π : A.chain.Channel → ProbabilityMeasure (Book (n+2))}

set_option synthInstance.maxSize 4096

open PMix.Lineage.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}

open Depth Screen


def offLaw (L : ProbabilityMeasure Picture) : Measure Plane :=
  ((L : Measure Picture).restrict apart).map Prod.snd

instance : IsFiniteMeasure (offLaw L) := by unfold offLaw; infer_instance

theorem off_le (L : ProbabilityMeasure Picture) :
    offLaw L ≤ (L.map Prod.snd : Measure Plane) :=
  Measure.map_mono Measure.restrict_le_self measurable_snd

theorem off_fst (v : A.SpectralView A.chain.channels u L b k π) :
    (offLaw L).map Prod.fst ≪ μ := by
  have he : (L.map Prod.snd : Measure Plane).map Prod.fst = μ :=
    congrArg ProbabilityMeasure.toMeasure (A.old_marginals v).1
  exact ((Measure.map_mono (off_le L) measurable_fst).trans_eq he).absolutelyContinuous

theorem off_snd (v : A.SpectralView A.chain.channels u L b k π) :
    (offLaw L).map Prod.snd ≪ μ := by
  have he : (L.map Prod.snd : Measure Plane).map Prod.snd = μ :=
    congrArg ProbabilityMeasure.toMeasure (A.old_marginals v).2
  exact ((Measure.map_mono (off_le L) measurable_snd).trans_eq he).absolutelyContinuous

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


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}

variable {L : ProbabilityMeasure Picture}
    {π : A.chain.Channel → ProbabilityMeasure (Book (n+2))}

set_option synthInstance.maxSize 4096

open PMix.Lineage.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}

open Depth Screen


def oldShift (U : Atlas n) (ω : ℕ → Fin U.m) :=
  Prod.map (exchange U.docket.π (U.docket.strip (U.parameter ω)))
    (exchange U.docket.π (U.docket.strip (U.parameter ω)))

def geomShift (U : Atlas n) (ω : ℕ → Fin U.m) (j : ℕ) :=
  Prod.map (actualFlow U ω j 1) (actualFlow U ω j 1)

def shiftAt (U : Atlas n) (ω : ℕ → Fin U.m) (j : ℕ) :=
  Prod.map (geomShift U ω j) (oldShift U ω)

include A in
theorem unit_scan (j : ℕ) (hp : p ∈ squareUnit) :
    actualFlow U ω j 1 ((U.stage ω j).scan p) =
      (U.stage ω j).scan (toss U.docket (U.parameter ω) 1 p) := by
  unfold actualFlow scaleAt roofAt
  rw [(U.stage ω j).source_scan (U.normalized ω) (A.scale_pos j) hp]

include A in
theorem unit_record (j k : ℕ) :
    shiftAt U ω j ∘ recordAt U ω j k =ᵐ[μ.prod μ]
      recordAt U ω j k ∘ toss U.docket (U.parameter ω) 1 := by
  filter_upwards [square_full,(toss_mp (R₀:=U.docket) (U.normalized ω) k).quasiMeasurePreserving.ae
    square_full] with p hp hk
  apply Prod.ext
  · simp only [Function.comp_apply,shiftAt,geomShift,recordAt,observe,Prod.map_apply,
      A.unit_scan _ hp,A.unit_scan _ hk,toss_comm U (U.parameter ω) k 1]
  exact Prod.ext rfl (congrArg Prod.fst (toss_comm U (U.parameter ω) 1 k p))

theorem old_mshift (U : Atlas n) (ω : ℕ → Fin U.m) : Measurable (oldShift U ω) := by
  have h := (exchange_preserves U.docket.π (U.docket.norm (U.normalized ω))).measurable
  exact h.prodMap h

include A in
theorem unit_preserves (j k : ℕ) :
    MeasurePreserving (shiftAt U ω j) (recordLaw U ω j k) (recordLaw U ω j k) := by
  have hm := A.mactualFlow j 1
  have hf : Measurable (shiftAt U ω j) := (hm.prodMap hm).prodMap (old_mshift U ω)
  have ho := A.record_mp j k
  have ht := toss_mp (R₀:=U.docket) (U.normalized ω) 1
  refine ⟨hf,?_⟩
  conv_lhs => rw [← ho.map_eq,Measure.map_map hf ho.measurable,
    Measure.map_congr (A.unit_record j k)]
  exact (ho.comp ht).map_eq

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


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}

variable {L : ProbabilityMeasure Picture}
    {π : A.chain.Channel → ProbabilityMeasure (Book (n+2))}

set_option synthInstance.maxSize 4096

open PMix.Lineage.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}

open Depth Screen


theorem unit_approach (v : A.SpectralView A.chain.channels u L b k π) :
    ∀ᵐ p ∂volume.restrict (domain U.ch.row u.val.1.1 u.val.1.2),
      Weak.Approaches (fun j ↦ actualFlow U ω (b j) 1) id p := by
  have hk : Tendsto (fun j ↦ (U.scaleAt ω (b j))⁻¹*((1:ℕ):ℝ)) atTop (𝓝 (0:ℝ)) := by
    simp only [Nat.cast_one,mul_one]
    exact (A.scale_top.comp v.high).inv_tendsto_atTop
  filter_upwards [A.flow_approach (k := fun _ ↦ 1) le_rfl hk v.state,
    ae_restrict_mem (domain_meas U.ch.row _ _)] with p hp hd
  unfold Weak.Approaches at *
  rw [flow,(A.Frame u).V.zero,A.on_read hd] at hp
  exact hp

theorem geom_approach (v : A.SpectralView A.chain.channels u L b k π) :
    ∀ᵐ q ∂(L.map Prod.fst : Measure Graph),
      Weak.Approaches (geomShift U ω ∘ b) id q := by
  have h := A.both v.state (A.picture_limit v.law)
  have ha := A.unit_approach v
  filter_upwards [h.fst.quasiMeasurePreserving.ae ha,h.snd.quasiMeasurePreserving.ae ha]
    with q h₁ h₂
  exact Weak.Approaches.pair (p := q) h₁ h₂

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


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}

variable {L : ProbabilityMeasure Picture}
    {π : A.chain.Channel → ProbabilityMeasure (Book (n+2))}

set_option synthInstance.maxSize 4096

open PMix.Lineage.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}

open Depth Screen


theorem exchange_clean {d : ℕ} {x : Row d} (σ : Equiv.Perm (Fin d)) (hx : Normalized x) :
    ∀ᵐ t ∂μ, ContinuousAt (exchange σ x) t := by
  have : NullSingletonClass μ := by unfold μ; infer_instance
  have hn : ∀ᵐ t ∂μ, ∀ i, t ≠ cut 1 x i := ae_all_iff.mpr fun i ↦ μ.ae_ne _
  have h : ∀ᵐ t ∂μ, t ∈ Ico (0:ℝ) 1 := ae_restrict_mem measurableSet_Ico
  filter_upwards [h,hn] with t ht hne
  rw [← src_cover hx] at ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  unfold ContinuousAt
  rw [exchange_apply σ hx hi]
  refine (tendsto_id.add_const _).congr' ?_
  filter_upwards [Ioo_mem_nhds (hi.1.lt_of_ne (hne i).symm) hi.2] with u hu
  exact (exchange_apply σ hx (i := i) (Ioo_subset_Ico_self hu)).symm

end Admitted
end PMix.Lineage.Atlas
end
