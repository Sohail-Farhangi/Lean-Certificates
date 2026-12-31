module

public import PCoeff.CavityWinning
public import PCoeff.CavitySmall

/-! # Fitting the compressed small-product event into a fixed set of finite volume -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Cavity
variable {f g : Fin k → ℕ} {N₀ : ℕ}

open Dock Return PMix.Marker Radial


theorem small_cover (p : Rows (Fin k)) (i : Fin k) (hu : 0 < u) :
    Dock.region p (compacted p i u) (readWidth i) ⊆ compress i u '' vault p i := by
  rintro ⟨x,z⟩ ⟨⟨hx,hz⟩,⟨⟨⟨hw,hs,he⟩,ha⟩,hh⟩⟩
  have hm : x i ∈ Ioc (1:ℝ) 2 := hh
  have ht : height p z ⬝ᵥ x ≤ 1 := ha.2
  have hr : z ∈ cone p := interior_subset hz
  let X : Fin k → ℝ := fun m ↦ x m / ratios i i u u m
  have hX (m) : 0 < ratios i i u u m := by unfold ratios; split_ifs <;> positivity
  refine ⟨(X,z),?_,Prod.ext ?_ rfl⟩
  · have hi : |X i| ≤ 4 := by
      rw [abs_of_pos (show 0 < X i from div_pos (hx i) (hX i))]
      simp [X,ratios]
      linarith only [hm.2]
    have hh' := winning_cap hx hr ht hm.1
    have hz' : |z i| ≤ 4 := (hs.trans hh').trans (by norm_num)
    apply Tame.cover
    refine ⟨⟨hi,hz',((prefix_le hr i).1.trans hh').trans (by norm_num)⟩,?_⟩
    intro m
    by_cases em : m = i
    · subst m; exact Or.inl ⟨hi,hz'⟩
    have hel := he m em
    have h₁ := hel.1.trans (mul_le_of_le_one_right hu.le ht)
    have h₂ := hel.2.trans (mul_le_of_le_one_right hu.le ht)
    have hb (v : ℝ) (hv : v * x m ≤ u) : |X m| * v ≤ 1 := by
      rw [abs_of_pos (show 0 < X m from div_pos (hx m) (hX m))]
      simp only [X,ratios,ite_eq_right em]
      rw [mul_comm,← mul_div_assoc,div_le_iff₀ hu,one_mul]
      exact hv
    exact Or.inr ⟨hw m em,hb _ h₂,
      hb _ ((mul_le_mul_of_nonneg_right (prefix_le hr m).1 (hx m).le).trans h₁),
      hb _ ((mul_le_mul_of_nonneg_right (prefix_le hr m).2 (hx m).le).trans h₁)⟩
  change stretch i i u u X = x
  ext m
  rw [stretch_at]
  exact mul_div_cancel₀ _ (hX m).ne'

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
