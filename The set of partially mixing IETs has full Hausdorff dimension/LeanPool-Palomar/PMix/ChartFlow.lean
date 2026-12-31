module

public import PMix.ChartResolve

/-! # Pointwise approximation of positive vertical motion -/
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
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



def translate (U : Atlas n) (ω : ℕ → Fin U.L.m) (t : ℝ) (j : ℕ) (p : Plane) :=
  (U.stage ω j).scan (toss (U.family.parameter ω) (delay U ω t j)
    (source (U.family.parameter ω) (U.scaleAt ω j) p))

def flow (u : U.states ω) (t : ℝ) (p : Plane) :=
  (A.Frame u).read ((A.Frame u).V.move t ((A.Frame u).put p.1 p.2))

theorem flow_limit {z : ℕ → Plane} (ht : 0 ≤ t) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hz : Tendsto z atTop (𝓝 p))
    (hp : p ∈ domain u.val.1.1 u.val.1.2)
    (hu : p.1 ∉ (A.layout u).field) (hv : p.2+t ∉ (A.layout u).field)
    (hz' : ∀ᶠ j in atTop, 0 ≤ (z j).2) :
    (A.flow u t p).1 ∉ (A.layout u).field ∧
    (A.flow u t p).2 - (p.2+t) ∈ (A.layout u).field ∧
    Tendsto (fun j ↦ translate U ω t (b j) (z j)) atTop (𝓝 (A.flow u t p)) := by
  obtain ⟨i,hi,hy⟩ := hp
  have h := reversal_valid (n+1)
  have hx : p.1 ∈ base u.val.1.1 :=
    piece_subset_base h.1 (fun j ↦ (h.2.2 j).1) (A.layout u).pos i hi
  have hs := hz.fst_nhds.prodMk_nhds (hz.snd_nhds.add ((A.delay_limit ht).comp hbig))
  have hm := A.scan_limit (p := (p.1,p.2+t)) hb hs hx (add_nonneg hy.1 ht) hu hv
  unfold flow
  rw [(A.Frame u).up]
  refine ⟨hm.1,hm.2.1,hm.2.2.congr' ?_⟩
  filter_upwards [hz'] with j hj
  exact congrArg (U.stage ω (b j)).scan (source_shift (x := U.family.parameter ω)
    (z j).1 (A.scale_pos (b j)) hj (delay U ω t (b j)))

end Admitted
end PMix.Reversal.Atlas
