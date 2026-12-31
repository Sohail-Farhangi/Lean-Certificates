module

public import PCoeff.ThornAcross
public import PCoeff.RankFaithful

/-! # The dual sweep inequality at faithful charts -/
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


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Rain
variable {F G : Set ℝ}


theorem dual (hp : p.Valid) (hx : ∀ i, 0 < x i) (hi : PMix.Window.Independent x)
    (hz : ∀ i, 0 < height p z i) (hf : Prism.Faithful p) (hd : 0 < d) (hs : 0 ≤ s)
    (f : Fin k → ℝ) :
    volume.real (sweep (p.iet x) (base x) (near p x s) ⌊∑ i, f i⌋₊) ≤
      volumeLoss p x f (-d) + (⌊∑ i, f i⌋₊ : ℕ)*s := by
  let A := sweep (p.iet x) (base x) (near p x s) ⌊∑ i, f i⌋₊
  let F := (good p x f (-d))ᶜ ∩ base x
  let G := good p x f (-d) ∩ A
  have he : A ⊆ F ∪ G := by
    intro a ha
    by_cases hg : a ∈ good p x f (-d)
    · exact Or.inr ⟨hg,ha⟩
    exact Or.inl ⟨hg,sweep_sub _ _ _ _ ha⟩
  have hn : volume (F ∪ G) ≠ ∞ := measure_ne_top_of_subset (union_subset
    inter_subset_right (inter_subset_right.trans (sweep_sub ..))) (finite_base x)
  exact (measureReal_mono he hn).trans ((measureReal_union_le F G).trans
    (add_le_add le_rfl (across hp hx hi hz hd hs
      (fun _ h ↦ faithful_run hf hd h.1) inter_subset_right)))

end Rain
end Harbor
end RankBand
end PMix.Fixed
