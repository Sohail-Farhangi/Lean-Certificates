module

public import PCoeff.HarborSingle
public import PCoeff.PrismSimple
public import PCoeff.MistSlice

/-! # Recognizing the breaks from the chamber order -/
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


open Prism.Hinge.Strand PMix.Window PMix.Fixed.Absolute.Frame

theorem inject (hp : p.Valid) (hs : Prism.Simple p) (hi : Independent x) :
    Function.Injective (p.jump x) := by
  intro i j h
  have hj (i : Fin k) (y : Fin k → ℝ) : y ⬝ᵥ height p (vector [i]) = p.jump y i := by
    rw [dotProduct_comm,← Arc.dual hp]
    simp [vector,dotProduct,Rauzy.visits]
  have hu := Defect.Riding.read_grid hi (grid_height p (vector_grid [i]))
    (grid_height p (vector_grid [j])) (by rw [hj,hj,h])
  apply hs
  intro z
  have hw := (hj i z).symm.trans (by rw [hu,hj])
  simpa only [height_jump,Pi.neg_apply,neg_inj] using hw

theorem seam_piece (hp : p.Valid) (hx : ∀ i, 0 < x i) (hi : Function.Injective (p.jump x))
    (hd : 0 ≤ d) (ha : a ∈ piece p.top x i) :
    a ∈ seam (p.iet x) (base x) d ↔ a < position p.top x i+d := by
  constructor
  · intro h
    by_contra! ht
    have hb : a-d ∈ piece p.top x i :=
      ⟨by linarith,(sub_le_self _ hd).trans_lt ha.2⟩
    rcases h with h|h
    · exact h (piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) hx _ hb)
    apply h
    rw [hp.iet_apply hx hb,hp.iet_apply hx ha]
    ring
  intro h
  by_cases ht : a-d ∈ base x
  · right
    obtain ⟨j,hj⟩ := hp.top_cover ht
    intro he
    rw [hp.iet_apply hx hj,hp.iet_apply hx ha] at he
    change a-d+p.jump x j = a+p.jump x i-d at he
    have he' : j = i := hi (by linarith)
    subst j
    linarith only [h,show position p.top x i ≤ a-d from hj.1]
  exact Or.inl ht

end Harbor
end RankBand
end PMix.Fixed
