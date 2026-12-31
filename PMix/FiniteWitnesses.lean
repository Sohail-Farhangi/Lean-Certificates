module

public import PMix.AffineWitness
public import PMix.DoubleTour
public import PMix.MarkedRatios
public import PMix.BoostPower

/-! # Finite drift witnesses for marked reversal sections at every grouping -/
@[expose] public section
noncomputable section
open Matrix
namespace PMix.Reversal.Marking
open PMix.Rauzy PMix.Wedge

variable {n d : ℕ} (P : Marking n)

theorem boosts (hd : 0 < d) (hn : 4 ≤ n+1) (hk : Even (n+1)) :
    Boosts (P.grouped d) := by
  let b : Fin (n+1) := ⟨1,by omega⟩
  let c : Fin (n+1) := ⟨2,by omega⟩
  have hb : 0 < b := (show (0:ℕ) < 1 by decide)
  have hc : b < c := (show (1:ℕ) < 2 by decide)
  have hz : c < Fin.last n := (show 2 < n by omega)
  have hu := P.right.product_isUnit ℝ
  have h := (P.ratios hd).separating hu P.unit_grouped hk
  let W (r : Fin (d+1)) := product ℝ P.A * P.matrix P.baseLetter ^ r.val
  have hw (r) : IsUnit (W r) :=
    (P.left.product_isUnit ℝ).mul ((P.unit_matrix P.baseLetter).pow _)
  apply h.affine (M := product ℝ P.B * topLoop ℝ n) (N := product ℝ P.B * slope c)
    P.unit_grouped hw (i := b) (j := Fin.last n)
  · rw [col_mul,col_mul]
    exact cross_col_ne hu (slope_rank hb hc hz)
  · intro m
    obtain ⟨E,he,heq⟩ := affine_loop (hb.trans hc) hz m
    obtain ⟨r,l,hl⟩ := P.embed hd he
    refine ⟨r,l,?_⟩
    rw [hl,heq,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_assoc]

theorem finite_witnesses (hd : 0 < d) (hn : 4 ≤ n+1) (hk : Even (n+1)) :
    ∃ F : Finset (Chunk P.Letter d),
      ∀ {η : Type} {D : η → Square (n+1)} {δ : ℝ}, Carries (P.grouped d) F D →
        (∀ i, Admissible δ (D i)) →
          Separating D ∧ ∀ C : ℝ, ∃ v, C < Wedge.second (multiply D v) := by
  obtain ⟨F,hf⟩ := (P.ratios hd).finite
  obtain ⟨G,hg⟩ := (P.boosts hd hn hk).finite
  classical
  refine ⟨F ∪ G,?_⟩
  intro η D δ h ha
  exact ⟨(hf (h.mono Finset.subset_union_left)).separating
    (P.right.product_isUnit ℝ) (fun i ↦ (ha i).unit) hk,
      (hg (h.mono Finset.subset_union_right)).high ha (by omega)⟩

end PMix.Reversal.Marking
