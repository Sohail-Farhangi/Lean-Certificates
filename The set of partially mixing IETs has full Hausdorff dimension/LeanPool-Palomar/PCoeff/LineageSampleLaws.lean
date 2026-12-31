module

public import PCoeff.LineageSamples
public import PMix.ReadStack
public import PMix.ReadCovariant
public import PMix.ReadComponents
public import PMix.ReadShared

/-! # Consistency of sampled laws and off-diagonal components -/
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
variable {g : X → U.states ω} {p : X → Graph}

variable [StandardBorelSpace X] [Nonempty X] {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {w : X → Y}
    {I : Type*} {T : I → X → X} {R : ℤ → X → X}
    (H : Components.Frame μ T w R) [Countable I] [MeasurableEq Y]

def Unpacks (u v : U.states ω) (z z' : Graph) : Prop :=
  Route.pairMap (A.Frame u) (A.Frame v) u.val.2.1
    ((A.Frame v).snapBack z') = (A.Frame u).snapBack z

def Stacks (g : X → U.states ω) (p : X → Graph) (S : X → X) (y : X) :=
  A.Unpacks (g y) (g (S y)) (p y) (p (S y))

theorem stack_law (hp : Measurable p) (hg : ∀ x y, w y = w x → g y = g x)
    (hl : ∀ᵐ x ∂μ, U.Link (g x).val (g (R 1 x)).val)
    (hh : ∀ᵐ y ∂μ, A.Stacks g p (R 1) y) :
    ∀ᵐ x ∂μ, MeasurePreserving
      (Route.pairMap (A.Frame (g x)) (A.Frame (g (R 1 x))) (g x).val.2.1)
      (A.sampled g p H.kernel (R 1 x)) (A.sampled g p H.kernel x) := by
  filter_upwards [H.split,H.keeps hh,hl,(H.levels 1).quasiMeasurePreserving.ae H.split]
    with x hx hs hlx hnext
  have hr := hx.2.2.2
  let F := Route.pairMap (A.Frame (g x)) (A.Frame (g (R 1 x))) (g x).val.2.1
  have hf : Measurable F := ((A.returns hlx).pair_emb _ _).measurable
  have he : (F ∘ A.sample (g (R 1 x)) p) ∘ R 1 =ᵐ[H.kernel x] A.sample (g x) p := by
    filter_upwards [hx.2.2.1,hr.quasiMeasurePreserving.ae hnext.2.2.1,hs] with y hy hy' h
    unfold Stacks at h
    rw [hg x y hy,hg (R 1 x) (R 1 y) hy'] at h
    exact h
  refine ⟨hf,?_⟩
  unfold sampled
  rw [Measure.map_map hf (A.msample _ hp),← hr.map_eq,
    Measure.map_map (hf.comp (A.msample _ hp)) hr.measurable,Measure.map_congr he]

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

def Runs (u : U.states ω) (t : ℝ) (z z' : Graph) : Prop :=
  (A.Frame u).V.together.move t ((A.Frame u).snapBack z) = (A.Frame u).snapBack z'

def Acts (g : X → U.states ω) (p : X → Graph) (S : X → X) (t : X → ℝ) (y : X) :=
  A.Runs (g y) (t y) (p y) (p (S y))

theorem covariant {τ : I → X → ℝ}
    (hg : ∀ x y, w y = w x → g y = g x)
    (ht : ∀ i x y, w y = w x → τ i y = τ i x)
    (hh : ∀ i, ∀ᵐ y ∂μ, A.Acts g p (T i) (τ i) y) :
    ∀ᵐ x ∂μ, ∀ i, A.Covaries g p H.kernel T x i (τ i x) := by
  filter_upwards [H.split,H.keeps (ae_all_iff.mpr hh)] with x hx hv
  intro i
  filter_upwards [hx.2.2.1,hv] with y hy h
  have e := h i
  unfold Acts at e
  rw [hg x y hy,ht i x y hy] at e
  exact e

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

structure Joining (u : U.states ω) (ν : Measure (A.Frame u).Pair) : Prop where
  prob : IsProbabilityMeasure ν
  first : ν.map Prod.fst = (A.Frame u).area
  second : ν.map Prod.snd = (A.Frame u).area
  vert : ∀ t : ℝ, MeasurePreserving ((A.Frame u).V.together.move t) ν ν
  erg : (A.Frame u).VErgodic ν
  rigid : ∀ Z : Set ℝ, Z.Countable → (∀ᵐ p ∂ν, (A.Frame u).dy p ∈ Z) →
    ∀ᵐ p ∂ν, p.1 = p.2

variable [StandardBorelSpace X] [Nonempty X] {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {w : X → Y}
    {I : Type*} {T : I → X → X} {R : ℤ → X → X}
    (H : Components.Frame μ T w R) [Countable I] [MeasurableEq Y]

structure Recording (A : U.Admitted ω D δ) (μ : Measure X) (w : X → Y)
    (R : ℤ → X → X) (T : I → X → X) (g : X → U.states ω) (p : X → Graph)
    (τ : I → X → ℝ) : Prop where
  geom : Measurable g
  obs : Measurable p
  freeze : ∀ x y, w y = w x → g y = g x
  time : ∀ i x y, w y = w x → τ i y = τ i x
  rat : ∀ q : ℚ, ∃ i, ∀ x, τ i x = q
  act : ∀ i, ∀ᵐ y ∂μ, A.Acts g p (T i) (τ i) y
  link : ∀ᵐ x ∂μ, U.Link (g x).val (g (R 1 x)).val
  stack : ∀ᵐ x ∂μ, A.Stacks g p (R 1) x

theorem components {τ : I → X → ℝ} (L : A.Recording μ w R T g p τ) :
    ∀ᵐ x ∂μ, A.Joining (g x) (A.sampled g p H.kernel x) := by
  have hv := A.covariant H L.freeze L.time L.act
  have hs := A.stack_law H L.obs L.freeze L.link L.stack
  have hu := A.stationary_offsets (H.levels 1) L.link hs
    (j := fun x ↦ (A.Frame (g x)).snapshot)
    (fun x ↦ (A.Frame (g x)).snapshot_emb)
    (A.sampled_tests (κ := H.kernel) L.geom L.obs)
  have hl : ∀ᵐ x ∂μ, ∀ i : ℕ, U.Link (g ((R 1)^[i] x)).val
      (g (R 1 ((R 1)^[i] x))).val :=
    ae_all_iff.mpr fun i ↦ ((H.levels 1).iterate i).quasiMeasurePreserving.ae L.link
  filter_upwards [H.split,hv,hu,hl] with x hx ht hd hlx
  let P : U.Path ω := ⟨fun i ↦ g ((R 1)^[i] x),fun i ↦ by
    rw [Function.iterate_succ_apply']
    exact hlx i⟩
  have hp : IsProbabilityMeasure (A.sampled g p H.kernel x) := A.sampled_prob (g := g) (κ := H.kernel) L.obs x
  have hq (q : ℚ) : ∃ i, A.Covaries g p H.kernel T x i q := by
    obtain ⟨i,hi⟩ := L.rat q
    exact ⟨i,hi x ▸ ht i⟩
  have vp := A.sampled_vertical L.obs hx.1 hq
  have he := A.sampled_ergodic L.obs hx.2.1 (fun i ↦ ⟨_,ht i⟩)
  have hm := @Path.marginals n U ω δ D P A (A.sampled g p H.kernel x) hp vp
  exact ⟨hp,hm.1,hm.2,vp,he,hd inferInstance (by exact hm.1.le.absolutelyContinuous)
    (by exact hm.2.le.absolutelyContinuous) vp he⟩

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

variable {A} {u : U.states ω} {ν : Measure (A.Frame u).Pair}
namespace Joining
variable (J : A.Joining u ν)
include J

theorem no_offsets (hne : ¬ ∀ᵐ p ∂ν, p.1 = p.2) {Z : Set ℝ} (hZ : Z.Countable) :
    ∀ᵐ p ∂ν, (A.Frame u).dy p ∉ Z := by
  by_contra h
  obtain ⟨D,hD,hd⟩ := (A.Frame u).heights_from_hit J.erg hZ h
  exact hne (J.rigid D hD hd)

theorem shared {ι : Type*} [Countable ι] {f : (A.Frame u).Points → ℝ}
    (tag : Sectors.Strip u.val.1.1 → ι) (G : ι → ℝ → ℝ)
    (hs : ∀ p, f p = G (tag p.val.1) p.val.2) (hf : Measurable f)
    (hc : ∀ᵐ x ∂(A.Frame u).area, Continuous (fun t ↦ f ((A.Frame u).V.move t x)))
    (hn : ¬ ∃ c, ∀ᵐ x ∂(A.Frame u).area, f x = c)
    (he : ∀ᵐ p ∂ν, f p.1 = f p.2) : ∀ᵐ p ∂ν, p.1 = p.2 := by
  have h₁ := hc
  have h₂ := hc
  rw [← J.first] at h₁ hn
  rw [← J.second] at h₂
  have hv := (ae_of_ae_map measurable_fst.aemeasurable h₁).and
    (ae_of_ae_map measurable_snd.aemeasurable h₂)
  have hu : ¬ ∃ c, ∀ᵐ p ∂ν, f p.1 = c := by
    rintro ⟨c,hc'⟩
    exact hn ⟨c,(ae_map_iff measurable_fst.aemeasurable
      (hf (measurableSet_singleton c))).mpr hc'⟩
  obtain ⟨Z,hZ,hz⟩ := (A.Frame u).strip_offsets J.erg J.vert tag G hs hf hv hu he
  exact J.rigid Z hZ hz

end Joining

end Admitted
end PMix.Lineage.Atlas
end
