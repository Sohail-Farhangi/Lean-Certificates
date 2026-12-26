module

public import IET.Lift

/-! # Flips reduce to ordinary interval exchanges without a time change -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Classical Topology InnerProductSpace

namespace IET

namespace Cover

variable {a b : ℝ} {P F : Set ℝ} {T : ℝ → ℝ}

theorem ordinary (hf : F.Finite)
    (hloc : ∀ x ∈ Ioo a b, x ∉ F → ∃ d : ℝ, ∀ᶠ y in 𝓝 x,
      (y ∈ P ↔ x ∈ P) ∧ T y = (if x ∈ P then -y else y) + d) :
    Ordinary a (mirror b a) (lift b P T) := by
  have hs (x : ℝ) (hx : x ∈ Ioo a b) (hx' : x ∉ F) :
      ∃ c : ℝ, ∀ᶠ y in 𝓝 x, step b P T y = y + c := by
    obtain ⟨d, hd⟩ := hloc x hx hx'
    refine ⟨if x ∈ P then 2*b-d else d, ?_⟩
    filter_upwards [hd] with y hy
    unfold step
    rw [hy.2]
    by_cases hp : x ∈ P <;> simp [hy.1, hp, mirror]; ring
  refine ⟨insert b (F ∪ mirror b '' F), (hf.union (hf.image _)).insert _, ?_⟩
  intro x hx hxf
  simp only [mem_insert_iff, mem_union, not_or] at hxf
  rcases lt_or_gt_of_ne hxf.1 with hlt | hgt
  · obtain ⟨c, hc⟩ := hs x ⟨hx.1, hlt⟩ hxf.2.1
    refine ⟨c, ?_⟩
    filter_upwards [hc, gt_mem_nhds hlt] with y hy hlt'
    exact (first hlt').trans hy
  · have hu : mirror b x ∈ Ioo a b := by
      have hh := hx.2
      unfold mirror at *
      constructor <;> linarith
    have hv : mirror b x ∉ F := fun h => hxf.2.2 ⟨mirror b x, h, twice x⟩
    obtain ⟨c, hc⟩ := hs _ hu hv
    refine ⟨-c, ?_⟩
    have hm : Continuous (mirror b) := continuous_const.sub continuous_id
    filter_upwards [(hm.tendsto x).eventually hc, lt_mem_nhds hgt] with y hy hgt'
    rw [lift, ite_eq_right (not_lt.mpr (le_of_lt hgt')), hy]
    unfold mirror
    ring

end Cover

theorem orientation_cover {a b : ℝ} {μ : Measure ℝ} {T : ℝ → ℝ}
    (h : IntervalModel a b μ T) (hs : Signed a b T) :
    ∃ S : ℝ → ℝ, IntervalModel a (Cover.mirror b a) (Cover.doubled b μ) S ∧
      Ordinary a (Cover.mirror b a) S ∧
      Cover.fold b ∘ S =ᵐ[Cover.doubled b μ] T ∘ Cover.fold b := by
  obtain ⟨P, hp, F, hf, hl⟩ := hs
  exact ⟨Cover.lift b P T, Cover.model h hp, Cover.ordinary hf hl, Cover.factor h hp⟩

/-- The ordinary-exchange statement needed for the whole reduction. -/
def OrdinaryAssertion : Prop :=
  ∀ {a b : ℝ} {μ : Measure ℝ} {T : ℝ → ℝ} (h : IntervalModel a b μ T),
    Ordinary a b T → NoDecay (pull h.preserves)

theorem signed_of_ordinary (ho : OrdinaryAssertion)
    {a b : ℝ} {μ : Measure ℝ} {T : ℝ → ℝ}
    (h : IntervalModel a b μ T) (hs : Signed a b T) : NoDecay (pull h.preserves) := by
  obtain ⟨S, hS, hOrd, hc⟩ := orientation_cover h hs
  exact NoDecay.factor h.preserves hS.preserves (Cover.fold_pres h) hc (ho hS hOrd)

end IET
