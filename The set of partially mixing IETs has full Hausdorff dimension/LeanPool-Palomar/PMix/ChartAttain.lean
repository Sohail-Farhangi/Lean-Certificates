module

public import PMix.ChartAligned
public import PMix.NearInclusion
public import PMix.ChartGeneric
public import PMix.SlideProbability

/-! # Realizing the alignment mass at a single fixed depth -/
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



theorem attain_aligned (ht : 0 < t) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    AttainsNear (exchange (evenOrder n) (U.family.parameter ω))
      ((A.Frame u).area.real (A.aligned u t)) := by
  rcases (A.aligned u t).eq_empty_or_nonempty with he | ⟨a,ha⟩
  · rw [he,measureReal_empty]
    exact fun _ h _ _ N ↦ ⟨N,le_rfl,h.trans_le measureReal_nonneg⟩
  obtain ⟨l',_,hl'⟩ := A.aligned_trail ht.le ha
  have hn : l' ≠ [] := by
    rintro rfl
    exact ht.ne hl'
  have hσ : IsProbabilityMeasure (A.Frame u).area := A.probability u
  have hm := measure_ne_top (A.Frame u).area (A.aligned u t)
  rw [(A.Frame u).area_apply] at hm
  rw [measureReal_def,(A.Frame u).area_apply]
  refine near_of_inclusion hm ((A.instant_top l' hn).comp hbig)
    (fun ε j ↦ returnRegion U ω (b j) (A.instant l' (b j)) ε)
    (fun ε j ↦ A.region_volume _ _ ε) ?_
  intro ε hε
  filter_upwards [generic_plane (A.layout u).field t] with p hp h
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨l,hl,he⟩ := A.aligned_trail ht.le ha
  have hq : ((A.Frame u).read ((A.Frame u).V.move t a)).1 ∈
      piece (reversal (n+1)).top u.val.1.1 ((A.Frame u).label a) := by
    rw [← ha.1]
    exact Return.in_piece (A.Frame u) _
  exact A.from_trail (p := (A.Frame u).read a) (q := (A.Frame u).read ((A.Frame u).V.move t a))
    hbig hb (Return.in_piece (A.Frame u) a) ((A.Frame u).ht_in a) hq hl he hl' hp.1 hp.2 hε

end Admitted
end PMix.Reversal.Atlas
