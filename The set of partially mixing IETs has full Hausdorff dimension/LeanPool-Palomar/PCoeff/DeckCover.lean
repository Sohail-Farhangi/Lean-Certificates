module

public import PCoeff.DeckPrice
public import PCoeff.DeckChrono

/-! # One-scale ball estimates, uniform in the order of reading -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}

namespace Pack
variable (D : Pack G C ρ n ι η)

open Radial
variable {d q : ℕ} {x : Space d} {r : ℝ} (V : Plane G d)

open LocalTest
variable [MeasurableSpace (ι ⊕ η)] {μ : Measure (ℕ → ι ⊕ η)} [IsProbabilityMeasure μ]

theorem cover (b : Bool) (m : ℕ) (hr : 0 < r) (hb : Budget D.law μ)
    (E : Set (ℕ → ι ⊕ η)) (h : ∀ᵐ ω ∂μ, ω ∈ E → D.Touch V (readWord b (word ω m)) x r) :
    μ.real E ≤ exp (tax C*m) * (V.cost * r^(d-1)) := by
  let s := (Finset.univ.image (List.ofFn : Word (ι ⊕ η) m → List (ι ⊕ η))).filter
    (fun w ↦ D.Touch V w x r)
  have hs : E ≤ᵐ[μ] ⋃ w ∈ s, cyl (readWord b w) := by
    filter_upwards [h] with ω hω hw
    refine Set.mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨?_,hω hw⟩,cyl_read b ω m⟩
    have he : (readWord b (word ω m)).length = m := by rw [read_length,length_word]
    have hv {w : List (ι ⊕ η)} (hh : w.length = m) : ∃ a : Word (ι ⊕ η) m, List.ofFn a = w := by
      subst m
      exact ⟨w.get,List.ofFn_get _⟩
    obtain ⟨a,ha⟩ := hv he
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩
  apply (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hs)).trans
  apply (measureReal_biUnion_finset_le s (fun w ↦ cyl (readWord b w))).trans
  apply (Finset.sum_le_sum (fun w _ ↦ price_read hb b w)).trans
  apply D.combined_price V s hr (fun w hw ↦ (Finset.mem_filter.mp hw).2)
  intro w hw
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
  exact List.length_ofFn

end Pack

end Deck

end PMix.Fixed
