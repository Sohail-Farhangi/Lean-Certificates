module

public import PCoeff.CutReduce
public import PCoeff.FogPrice

/-! # Arbitrary hits seen at a wide cut have sparse flags -/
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


theorem sparse (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ cone p)
    (hs : s ≠ 0) (ha : ∀ i, |s| ≤ y i)
    (hg : rim p x (product ℝ l *ᵥ f) s ≤ |s|)
    (hd : height p (product ℝ l *ᵥ z) ⬝ᵥ x -
      value p x (product ℝ l *ᵥ z) (product ℝ l *ᵥ f) s ≤ u) :
    Scarce q z (2*u/|s|) := by
  intro m n he
  have ht := cone_walk h hp hz
  have hn : (Finset.univ : Finset (Fin k)).Nonempty := ⟨m,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image _ (Suspend.up q z) hn
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image _ (dn q z) hn
  have hc : Caps q z (Suspend.up q z i + dn q z j) := fun o ↦
    ⟨(hi o (Finset.mem_univ _)).trans (le_add_of_nonneg_right (ht.2 _)),
      (hj o (Finset.mem_univ _)).trans (le_add_of_nonneg_left (ht.1 _))⟩
  have hh := reduce h hp hw hz (ht.1 i) (ht.2 j) hc (ha i) (ha j) le_rfl le_rfl hg hd
  have one (g : Fin k → ℝ) (w : Fin k) (hm : ∀ o ∈ Finset.univ, g o ≤ g w)
      (hb : ∀ o, o ≠ w → min (g o) (g w) * min (y o) |s| ≤ u) :
      min (g m) (g n) * |s| ≤ u := by
    have hc (o) (ho : o ≠ w) : g o * |s| ≤ u := by
      simpa only [min_eq_left (hm o (Finset.mem_univ _)),min_eq_right (ha o)] using hb o ho
    by_cases h' : m = w
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans
        (hc n (h' ▸ Ne.symm he))
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (hc m h')
  rw [le_div_iff₀ (abs_pos.mpr hs),add_mul,two_mul]
  exact add_le_add (one _ i hi hh.1) (one _ j hj hh.2)

end RankBand

end PMix.Fixed
