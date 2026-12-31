module

public import PMix.CountNow
public import PMix.PhaseTally

/-! # Finite count vectors stabilize in a generic chart -/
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



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


def steady (u : U.states ω) (t : ℝ) (p : Plane) :=
  number u.val.1.2 (p.2+t-(A.flow u t p).2)

set_option maxHeartbeats 420000 in
theorem tallyNow_limit {z : ℕ → Plane} {k : ℕ → ℕ} (ht : 0 ≤ t)
    (hk : Tendsto (fun j ↦ (U.scaleAt ω (b j))⁻¹*(k j:ℝ)) atTop (𝓝 t))
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hz : Tendsto z atTop (𝓝 p))
    (hp : p ∈ domain u.val.1.1 u.val.1.2)
    (hu : p.1 ∉ (A.layout u).field) (hv : p.2+t ∉ (A.layout u).field)
    (hz' : ∀ᶠ j in atTop, 0 ≤ (z j).2) :
    ∀ᶠ j in atTop, tallyNow U ω (b j) (k j) (z j) = A.steady u t p := by
  obtain ⟨i,hi,hy⟩ := hp
  have h := reversal_valid (n+1)
  have hx : p.1 ∈ base u.val.1.1 :=
    piece_subset_base h.1 (fun j ↦ (h.2.2 j).1) (A.layout u).pos i hi
  obtain ⟨l,q,hq⟩ := trail_exists (p := (p.1,p.2+t)) (A.layout u).pos (A.min_roof u)
    A.reg.rich.pos hx (add_nonneg hy.1 ht)
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 (A.layout u).board.w) := hb.fst_nhds.fst_nhds
  have hr : Tendsto (U.rAt ω ∘ b) atTop (𝓝 (A.layout u).board.r) := hb.fst_nhds.snd_nhds
  have hs := hz.fst_nhds.prodMk_nhds (hz.snd_nhds.add hk)
  obtain ⟨_,_,Q,_,h⟩ := Trail.stable (A.Frame u) hq hw hr hs hu hv
  have he : A.flow u t p = q := by
    unfold flow
    rw [(A.Frame u).up]
    rw [Trail.read (A.Frame u) hq]
  have htally : coord u.val.1.2 (tally l) = p.2+t-q.2 := by
    rw [eq_sub_iff_add_eq,add_comm]
    have ha := hq.time
    rw [ticks_tally] at ha
    exact ha
  have hd : Function.Injective (coord u.val.1.2) := (A.layout u).board.indep
  rw [steady,he,← htally,number_eq hd]
  filter_upwards [h,hz',first_stable hr hd (tally l)] with j hj hyj hst
  unfold tallyNow
  rw [← A.ticks_now (p := z j) (j := b j) (k := k j) hyj hj]
  exact hst

end Admitted
end PMix.Reversal.Atlas
