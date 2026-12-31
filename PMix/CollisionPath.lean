module

public import PMix.CollisionGap
public import PMix.CollisionReturn

/-! # A uniform isolation criterion along a path of comparison laws -/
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

variable {X : Type*} [MeasurableSpace X]

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation

variable {ν : P.Law A} {L a k R : ℝ}

def displaced (E : Set (P.rows A 0).Points) (L a k R : ℝ) :=
  ∀ᶠ j in atTop, (P.rows A j).Displaced
    (Return.unwrap (P.rows A 0) (P.rows A j) (P.scale j) ⁻¹' E) L a k (R * P.scale j)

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
  exact (P.rows A j).force_gap M hL (fun i ↦ hl.trans (A.lower_roof _ i)) hk ha
    (A.bounds (P.pt j)).1.2.2 hr'.le (hv j).first (hv j).second (hv j).vert hj
    (hm.preimage (Return.borel _ _ _)) hu hd'

end Path
end PMix.Reversal.Atlas
