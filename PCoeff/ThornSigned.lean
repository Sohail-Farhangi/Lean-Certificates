module

public import PCoeff.ThornStart

/-! # A signed sweep bound for a faithful chart -/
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


theorem signed_sweep (hp : p.Valid) (hx : ∀ i, 0 < x i) (hi : PMix.Window.Independent x)
    (hz : ∀ i, 0 < height p z i) (hf : Prism.Faithful p) (hd : 0 ≤ d)
    (f : Fin k → ℝ) (s : ℝ) :
    volume.real (sweep (p.iet x) (base x) (near p x d) ⌊∑ i, f i⌋₊) ≤
      volumeLoss p x f s + (⌊∑ i, f i⌋₊ : ℕ)*d := by
  let A := sweep (p.iet x) (base x) (near p x d) ⌊∑ i, f i⌋₊
  let F := base x \ startSet p x f s
  let G := startSet p x f s ∩ A
  have he : A ⊆ F ∪ G := by
    intro a ha
    by_cases hg : a ∈ startSet p x f s
    · exact Or.inr ⟨hg,ha⟩
    exact Or.inl ⟨sweep_sub _ _ _ _ ha,hg⟩
  have hn : volume (F ∪ G) ≠ ∞ := measure_ne_top_of_subset (union_subset
    sdiff_subset (inter_subset_right.trans (sweep_sub ..))) (finite_base x)
  exact (measureReal_mono he hn).trans ((measureReal_union_le F G).trans
    (add_le_add (start_loss p x f s).le (either hp hx hi hz hd
      (fun _ h ↦ start_run hf h.1) inter_subset_right)))

end Rain
end Harbor
end RankBand
end PMix.Fixed
