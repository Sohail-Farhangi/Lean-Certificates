module

public import PCoeff.LineageSampleLaws
public import PCoeff.FabricMisfit
public import PMix.CollisionReturn
public import PMix.CollisionPath

/-! # Isolation along a recurrent sequence of comparison laws -/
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

open PMix.Isolation
variable {κ : Kernel X X} [IsMarkovKernel κ]

theorem offset_mass (hg : Measurable g) (hp : Measurable p) (r : ℝ) :
    Measurable fun x ↦ Isolation.mass (A.sampled g p κ x) (A.Frame (g x)).dy r := by
  let M := A.canopy (hg.comp (measurable_fst (β := X)))
  have hm := M.watch (hp.comp (measurable_snd (α := X)))
  exact measurable_mass (Y := fun x ↦ (A.Frame (g x)).Pair)
    (F := fun x ↦ (A.Frame (g x)).dy) (p := fun x ↦ A.sample (g x) p)
    (fun x ↦ (A.Frame (g x)).mdy) (fun x ↦ A.msample (g x) hp)
    (hm.snd.snd.sub hm.fst.snd) r

variable {μ : Measure X} [IsFiniteMeasure μ] {S : X → X}

theorem offset_returns (hS : MeasurePreserving S μ μ)
    (hg : Measurable g) (hp : Measurable p) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ x ∂μ, A.Joining (g x) (A.sampled g p κ x) →
      (¬ ∀ᵐ z ∂A.sampled g p κ x, z.1 = z.2) →
      ∃ r > 0, ∃ᶠ j in atTop, Isolation.mass (A.sampled g p κ (S^[j] x))
        (A.Frame (g (S^[j] x))).dy r < b := by
  have hv (i : ℕ) := visit hS (measurableSet_lt
    (A.offset_mass (κ := κ) hg hp (1 / ((i:ℝ)+1))) (measurable_const (a := b)))
  filter_upwards [ae_all_iff.mpr hv] with x hx
  intro J hn
  have hprob := J.prob
  have ha (c : ℝ) : ∀ᵐ z ∂A.sampled g p κ x, (A.Frame (g x)).dy z ≠ c :=
    J.no_offsets hn (countable_singleton c)
  obtain ⟨i,hi⟩ := sparse (A.Frame (g x)).mdy ha hb
  exact ⟨1 / ((i:ℝ)+1),by positivity,hx i hi⟩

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

variable {X : Type*} [MeasurableSpace X]

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation

variable {ν : P.Law A} {L a k R : ℝ}

def displaced (E : Set (P.rows A 0).Points) (L a k R : ℝ) :=
  ∀ᶠ j in atTop, (P.rows A j).Displaced
    (Route.unwrap (P.rows A 0) (P.rows A j) (P.scale j) ⁻¹' E) L a k (R * P.scale j)

theorem isolated (M : Net a)
    (hL : 0 < L) (hl : 16*L ≤ δ) (hk : 0 < k) (ha : 2*a ≤ L)
    (h : P.Transport A ν) (hv : ∀ j, A.Joining (P.pt j) (ν j))
    {E : Set (P.rows A 0).Points} (hm : MeasurableSet E) (he : (P.rows A 0).Layer E)
    (hd : P.displaced A E L a k R)
    (hc : ∃ r > 0, ∃ᶠ j in atTop, Isolation.mass (ν j) (P.rows A j).dy r <
      M.quota (n+1) * M.quota (n+1)) :
    k/4 < (ν 0).real ((P.rows A 0).clash E) * (2*L) := by
  obtain ⟨r,hr,hc⟩ := hc
  have ht : Tendsto (fun j ↦ R * P.scale j) atTop (𝓝 0) := by
    simpa using (P.tends A).const_mul R
  obtain ⟨j,hj,hd',hr'⟩ := (hc.and_eventually (hd.and (ht.eventually (gt_mem_nhds hr)))).exists
  have hp := (hv j).prob
  have hσ := A.probability (P.pt j)
  have hu := (P.from_start A j).back_layer (P.rows A 0) (P.rows A j) he
  rw [← (P.initial A h j).measureReal_preimage ((P.rows A 0).clash_meas hm).nullMeasurableSet]
  exact (P.rows A j).force_gap M hL (fun i ↦ by rw [rows,A.roof]; exact hl.trans (A.lower_roof _ i)) hk ha
    (by rw [rows,A.roof]; exact (A.bounds (P.pt j)).1.2.2) hr'.le (hv j).first (hv j).second (hv j).vert hj
    (hm.preimage (Route.measurable)) hu hd'

end Path
end PMix.Lineage.Atlas
end
