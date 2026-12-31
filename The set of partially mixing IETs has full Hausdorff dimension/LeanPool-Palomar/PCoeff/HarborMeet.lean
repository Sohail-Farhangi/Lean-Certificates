module

public import PCoeff.HarborCount
public import PCoeff.HarborBound

/-! # Large sets of breaks force a short connection -/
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


variable {G B : Set ℝ}

def Meeting (T : ℝ → ℝ) (B G : Set ℝ) (n : ℕ) :=
  ∃ a ∈ B, ∃ j, 0 < j ∧ j < n ∧ T^[j] a ∈ G

theorem connected (hp : p.Valid) (hx : ∀ i, 0 < x i) (hd : 0 ≤ d)
    (hs : G = base x ∩ seam (p.iet x) (base x) d)
    (hb : MeasurableSet B) (hg : B ⊆ G)
    (hl : d + 2 * volume.real (errorSet p x n s) < n * volume.real B) :
    Meeting (p.iet x) B G n ∨ Meeting (p.iet x) G B n := by
  subst G
  by_contra hbad
  apply hl.not_ge
  refine (alone_le (Mosaic.raw_preserves hp hx) (finite_base x) measurableSet_Ico hb
    (hg.trans inter_subset_left) (hg.trans inter_subset_right) ?_).trans
      (single_bound hp hx hd s n)
  intro a ha j hj hc i hi hi'
  have hm := (hp.iet_mapsTo hx).iterate i ha
  rcases lt_trichotomy i j with ht|ht|ht
  · apply False.elim
    apply hbad
    right
    exact ⟨_,⟨hm,hi'⟩,j-i,by omega,by omega,by
      rwa [← Function.iterate_add_apply,Nat.sub_add_cancel ht.le]⟩
  · exact ht
  apply False.elim
  apply hbad
  left
  exact ⟨_,hc,i-j,by omega,by omega,by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel ht.le]
    exact ⟨hm,hi'⟩⟩

end Harbor
end RankBand
end PMix.Fixed
