module
public import Szemeredi.GraphBoundedVariance

@[expose] public section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology Classical

namespace Szemeredi.Graph

/-! # Bounded measurable forms of all scalar admissibility tests

In particular, output consistency of restrictions follows from the
joint law condition alone. No continuity of the restriction map and
no compatibility at individual times are assumed. -/

variable {M G X J Y R : Type*} [Semigroup M] [Semigroup G] [MeasurableSpace X]
    [MeasurableSpace Y] [Fintype J]
    {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {q : Ultrafilter M} {p : Ultrafilter G}

namespace FaceAction
variable {D : FaceAction M J Y} {ρ ν : ProbabilityMeasure (Cell J Y)}

theorem output_products (hw : D.consistent ν) (h : D.motion.Sends ν ρ q)
    {f : J → Y → 𝕜} (hf : ∀ i, Measurable (f i)) {B : ℝ} (hb : ∀ i x, ‖f i x‖ ≤ B) :
    Tendsto (fun s => ∫ z, ∏ i, f i (D.act s i (z i)) ∂(ν : Measure (Cell J Y))) (q : Filter M)
      (𝓝 (∫ z, ∏ i, f i (z i) ∂(ρ : Measure (Cell J Y)))) :=
  CoordinateTests.product (φ := D.motion.act) (ρ := D.marg)
    (fun s i => (D.mp s i).comp (hw i)) measurable_id
    (fun A ha => h _ ⟨A,ha,rfl⟩) hf hb

theorem restriction_squared (hr : D.consistent ρ) (h : D.motion.Sends ρ ρ q)
    {i j : J} (hij : i ≠ j) {r : Y → Y} (hrm : Measurable r)
    (hrec : ∀ᵐ z ∂(ρ : Measure (Cell J Y)), z i = r (z j))
    {f : Y → 𝕜} (hf : Measurable f) {B : ℝ} (hb : ∀ y, ‖f y‖ ≤ B) :
    Tendsto (fun s => ∫ y, ‖f (r (D.act s j y)) - f (D.act s i (r y))‖ ^ 2
        ∂(D.marg j : Measure Y)) (q : Filter M) (𝓝 0) := by
  let U (a : J) : Y → 𝕜 := if a = j then f ∘ r else f
  have hu (a : J) : Measurable (U a) := by
    by_cases he : a = j
    · simpa only [U,ite_eq_left he] using hf.comp hrm
    · simpa only [U,ite_eq_right he] using hf
  have hB (a : J) (y : Y) : ‖U a y‖ ≤ B := by
    by_cases he : a = j
    · simpa only [U,ite_eq_left he,Function.comp_apply] using hb (r y)
    · simpa only [U,ite_eq_right he] using hb y
  have ht := CoordinateTests.bounded (φ := D.motion.act) (ρ := D.marg)
    (μ := ρ) (ν := ρ) (p := q) (fun s i => (D.mp s i).comp (hr i)) measurable_id
    (fun A ha => h _ ⟨A,ha,rfl⟩) hu hB
    (F := fun x => ‖x j - x i‖ ^ 2) (by fun_prop)
  have hz : (∫ z, ‖U j (z j) - U i (z i)‖ ^ 2 ∂(ρ : Measure (Cell J Y))) = 0 := by
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
    filter_upwards [hrec] with z he
    simp [U,hij,he]
  rw [← hz]
  refine ht.congr' (Eventually.of_forall fun s => ?_)
  have hm : Measurable (fun y => ‖f (r (D.act s j y)) - f (D.act s i (r y))‖ ^ 2) :=
    ((hf.comp (hrm.comp (D.mp s j).measurable)).sub
      (hf.comp ((D.mp s i).measurable.comp hrm))).norm.pow_const _
  dsimp only
  rw [← (hr j).map_eq,integral_map_of_stronglyMeasurable (hr j).measurable hm.stronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hrec] with z he
  change ‖U j (D.act s j (z j)) - U i (D.act s i (z i))‖ ^ 2 = _
  simp [U,hij,he]

end FaceAction

namespace Presentation
variable {P : Presentation M G X J Y R}

theorem bounded_output (hq : q ∈ P.admissible p) (l : Bool)
    {f : J → Y → 𝕜} (hf : ∀ i, Measurable (f i)) {B : ℝ} (hb : ∀ i x, ‖f i x‖ ≤ B) :
    Tendsto (fun s => ∫ z, ∏ i, f i (P.maps.act s i (z i))
        ∂(P.law l : Measure (Cell J Y))) (q : Filter M)
      (𝓝 (∫ z, ∏ i, f i (z i) ∂(P.ref : Measure (Cell J Y)))) := by
  obtain ⟨_,_,hr,hw⟩ := admissible_iff.mp hq
  cases l
  · exact FaceAction.output_products P.href hr hf hb
  · exact FaceAction.output_products P.hwit hw hf hb

theorem bounded_row (hq : q ∈ P.admissible p) (i : R)
    {μ : ProbabilityMeasure X}
    (hx : MeasurePreserving (P.row i) (P.maps.marg (P.face i) : Measure Y) (μ : Measure X))
    (hm : ∀ g, MeasurePreserving (P.move i g) (μ : Measure X) (μ : Measure X))
    {f : X → 𝕜} (hf : Measurable f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) :
    Tendsto (fun s => ∫ z, ‖f (P.row i (P.maps.act s (P.face i) z)) -
        f (P.move i (P.time s) (P.row i z))‖ ^ 2 ∂(P.maps.marg (P.face i) : Measure Y))
      (q : Filter M) (𝓝 0) :=
  CoordinateTests.compare_squared (u := fun s => P.row i ∘ P.maps.act s (P.face i))
    (v := fun s => P.move i (P.time s) ∘ P.row i)
    (fun s => hx.comp (P.maps.mp s _)) (fun s => (hm (P.time s)).comp hx)
    ((admissible_iff.mp hq).2.1 i) hf hb

/-- The physical identity for every product of bounded real or complex row tests. -/
theorem physical_products [Fintype R] {μ : ProbabilityMeasure X} {x : Cell J Y → X}
    (hx : MeasurePreserving x (P.wit : Measure (Cell J Y)) (μ : Measure X))
    (hd : ∀ᵐ z ∂(P.wit : Measure (Cell J Y)), ∀ i, P.read i z = x z)
    (hm : ∀ i g, MeasurePreserving (P.move i g) (μ : Measure X) (μ : Measure X))
    (hq : q ∈ P.admissible p)
    {f : R → X → 𝕜} (hf : ∀ i, Measurable (f i)) {B : ℝ} (hb : ∀ i x, ‖f i x‖ ≤ B) :
    Tendsto (fun g => ∫ z, ∏ i, f i (P.move i g z) ∂(μ : Measure X)) (p : Filter G)
      (𝓝 (∫ z, ∏ i, f i (P.read i z) ∂(P.ref : Measure (Cell J Y)))) :=
  CoordinateTests.product (φ := fun g z i => P.move i g z) (ψ := fun z i => P.read i z)
    (ρ := fun _ => μ) (fun g i => hm i g)
    (Measurable.of_eval fun i => (P.meas i).comp (measurable_pi_apply _))
    (fun _ ha => physical hx hd hq ha) hf hb

end Presentation

end Szemeredi.Graph
