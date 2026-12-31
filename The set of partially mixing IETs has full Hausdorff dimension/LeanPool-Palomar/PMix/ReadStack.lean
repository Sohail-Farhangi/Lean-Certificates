module

public import PMix.ReadKernel
public import PMix.ReadProjected

/-! # Compatibility with the shift passes to component laws -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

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
  Return.pairMap (A.Frame u) (A.Frame v) u.val.2.1
    ((A.Frame v).decode z') = (A.Frame u).decode z

def Stacks (g : X → U.states ω) (p : X → Graph) (S : X → X) (y : X) :=
  A.Unpacks (g y) (g (S y)) (p y) (p (S y))

theorem stack_law (hp : Measurable p) (hg : ∀ x y, w y = w x → g y = g x)
    (hl : ∀ᵐ x ∂μ, U.Link (g x).val (g (R 1 x)).val)
    (hh : ∀ᵐ y ∂μ, A.Stacks g p (R 1) y) :
    ∀ᵐ x ∂μ, MeasurePreserving
      (Return.pairMap (A.Frame (g x)) (A.Frame (g (R 1 x))) (g x).val.2.1)
      (A.sampled g p H.kernel (R 1 x)) (A.sampled g p H.kernel x) := by
  filter_upwards [H.split,H.keeps hh,hl,(H.levels 1).quasiMeasurePreserving.ae H.split]
    with x hx hs hlx hnext
  have hr := hx.2.2.2
  let F := Return.pairMap (A.Frame (g x)) (A.Frame (g (R 1 x))) (g x).val.2.1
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
end PMix.Reversal.Atlas
