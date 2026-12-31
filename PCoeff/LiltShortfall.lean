module

public import PCoeff.LiltHeads
public import PCoeff.CutPath

/-! # The boundary budget forces bad points in the first strip -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Lilt
open Prism Harbor Traverse Traverse.Region PMix.Fixed.Order
variable {M N : ℕ} {g e E : ℝ} {B C : List (Fin k)}


theorem shortfall (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hi : |e| ≤ x i) (hj : L p x j + x j = L p x i)
    (hc : c ≤ |e|) (hu : c ≤ x j) (hv : c ≤ g-x j) (hg : |e| ≤ g/2)
    (hr : rim p x f e ≤ |e|) :
    ∃ G, MeasurableSet G ∧ G ⊆ strip p x i g e ∧ G ⊆ (good p x f e)ᶜ ∧
      c ≤ volume.real G := by
  obtain ⟨F,hF,h₀,h₁,h₂⟩ := Lilt.heads hi hj hc hu hv hg
  let S := good p x f e
  have hm := meas_good p x f e
  have hn : volume (S ∩ near p x |e|) ≠ ∞ := measure_ne_top_of_subset
    (inter_subset_right.trans (near_sub hp hx _)) (finite_base x)
  refine ⟨F ∩ Sᶜ,hF.inter hm.compl,inter_subset_left.trans h₀,inter_subset_right,?_⟩
  have hs : F ⊆ (S ∩ near p x |e|) ∪ (F ∩ Sᶜ) := by
    intro a ha
    by_cases hh : a ∈ S
    · exact Or.inl ⟨hh,h₁ ha⟩
    exact Or.inr ⟨ha,hh⟩
  have hf : volume (F ∩ Sᶜ) ≠ ∞ := measure_ne_top_of_subset
    (inter_subset_left.trans (h₁.trans (near_sub hp hx _))) (finite_base x)
  have hb := h₂.trans ((measureReal_mono hs (measure_union_ne_top hn hf)).trans
    (measureReal_union_le ..))
  rw [near_mass hp hx hm] at hb
  unfold rim at hr
  linarith only [hb,hr]

end Lilt
end RankBand
end PMix.Fixed
