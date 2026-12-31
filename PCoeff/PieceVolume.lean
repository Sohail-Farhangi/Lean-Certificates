module

public import PCoeff.ColumnLength
public import PCoeff.PositiveCone

/-! # Absolute cone mass of a finite walk -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Speed
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k N : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {W l : List (Arrow (Fin k))} {x y : Fin k → ℝ} {M D K B m : ℝ}

variable {A J v w : List (Arrow (Fin k))} {ρ : ℝ}


def piece (l : List (Arrow (Fin k))) := cap (1:Fin k → ℝ) ∩ raw l
def vol (l : List (Arrow (Fin k))) := volume.real (piece l)

theorem piece_as_image (h : Walk p l q) :
    piece l = (Matrix.toLin' (product ℝ l)) '' cap (final l 1) := by
  ext z
  constructor
  · rintro ⟨hz,y,hy,rfl⟩
    refine ⟨y,⟨hy,?_⟩,rfl⟩
    unfold final
    rw [← Matrix.dotProduct_mulVec]
    exact hz.2
  rintro ⟨y,hy,rfl⟩
  refine ⟨⟨h.product_pos hy.1,?_⟩,y,hy.1,rfl⟩
  rw [Matrix.toLin'_apply,Matrix.dotProduct_mulVec]
  exact hy.2

theorem piece_formula (h : Walk p l q) :
    (∏ i, final l 1 i) * vol l = total k := by
  have he := (final_tall (tall_one _) l).weight_total
  rw [weight,inter_univ] at he
  rw [vol,piece_as_image h,measureReal_def,Measure.addHaar_image_linearMap,
    LinearMap.det_toLin',h.det_product,abs_one,ENNReal.ofReal_one,one_mul]
  exact he

theorem marked_floor (hA : Walk r A r) (hJ : Walk r J r) (hv : Walk r v r) :
    total k ≤ ((2:ℝ)^J.length * length (Rauzy.segment A J v))^k *
      vol (marked A J v) := by
  rw [← piece_formula (marked_walk hA hJ hv)]
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  have hm := final_tall (tall_one k) (marked A J v)
  have h₀ : 0 ≤ length (Rauzy.segment A J v) := (Nat.cast_nonneg _).trans (length_ge _)
  have hh := final_bound h₀ (component (Rauzy.segment A J v)) J
  have he : ∀ i, final (marked A J v) 1 i ≤ 2^J.length * length (Rauzy.segment A J v) := by
    rw [marked,final_append]
    exact hh
  simpa only [prod_const,card_univ,Fintype.card_fin] using Finset.prod_le_prod₀
    (s:=Finset.univ) (fun i _ ↦ (hm.pos i).le) (fun i _ ↦ he i)

end Speed

end PMix.Fixed
