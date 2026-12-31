module

public import PMix.OrbitNull

/-! # Measurable graphs cannot carry mass on infinite stabilizer orbits -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory Function
open scoped Function
open scoped Classical ENNReal
variable {X Γ : Type*} [MeasurableSpace X] [MeasurableEq X] {g : Γ → X → X}
    {ν : Measure (X × X)} {f : X → X} {N : ℕ}


variable [IsFiniteMeasure ν] [Countable Γ] [Nonempty Γ]

theorem ae_diagonal (hg : ∀ a, Measurable (g a))
    (hp : ∀ a, MeasurePreserving (Prod.map (g a) (g a)) ν ν)
    {F : ℕ → X → X} (hf : ∀ n, Measurable (F n))
    (hc : ∀ᵐ p ∂ν, ∃ n, p.2 = F n p.1)
    (hm : ∀ᵐ p ∂ν, p.1 ≠ p.2 → Mobile g p.1 p.2) :
    ∀ᵐ p ∂ν, p.1 = p.2 := by
  have hh : ∀ᵐ p ∂ν, ∀ n, p ∉ above {x | Mobile g x (F n x)} (F n) := by
    rw [ae_all_iff]
    intro n
    exact ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using mobile_null hg (hf n) hp)
  filter_upwards [hc,hm,hh] with p h h' h''
  obtain ⟨n,hn⟩ := h
  exact by_contra fun hne ↦ h'' n ⟨(show Mobile g p.1 (F n p.1) from hn ▸ h' hne),hn⟩

def HasRegion (g : Γ → X → X) (y : X) :=
  ∃ (patches : Set (Set X)) (O U V : Set X) (z w : X),
    Region patches O ∧ Seed patches U V z w ∧
      (∀ T ∈ patches, Localized g T) ∧ O.Infinite ∧ y ∈ O

theorem joining_diagonal (hg : ∀ a, Measurable (g a))
    (hp : ∀ a, MeasurePreserving (Prod.map (g a) (g a)) ν ν)
    {F : ℕ → X → X} (hf : ∀ n, Measurable (F n))
    (hc : ∀ᵐ p ∂ν, ∃ n, p.2 = F n p.1)
    (hm : Moves g) (hr : ∀ᵐ p ∂ν, HasRegion g p.2) :
    ∀ᵐ p ∂ν, p.1 = p.2 := by
  refine ae_diagonal hg hp hf hc ?_
  filter_upwards [hr] with p h
  obtain ⟨_,_,_,_,_,_,h,hs,hl,ho,hy⟩ := h
  exact h.mobile hs hm hl ho hy

end PMix.Sectors
