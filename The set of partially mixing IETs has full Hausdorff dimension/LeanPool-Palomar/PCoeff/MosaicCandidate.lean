module

public import PCoeff.MosaicPrune
public import PCoeff.MosaicVaried
public import PCoeff.EdgeFinite

/-! # Choosing a comparison word and bounding its short visits -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}

variable {u : List (Fin k)} {f g : ℝ → ℝ} {C : ℝ}


theorem candidate (h : Rail p w) (hx : ∀ i, 0 < x i)
    (hs : share (good p x v s)ᶜ (base x) < x w) :
    ∃ u ∈ eligible p v, True := by
  by_contra! hn
  have he : good p x v s = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨u,hu,_,he⟩ := ht.2.2
    exact hn u ⟨hu,he⟩
  rw [he,compl_empty,share,univ_inter,base,measureReal_def,Real.volume_Ico,sub_zero,
    ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ ↦ (hx i).le)),← h.last_eq x] at hs
  exact hs.not_ge (le_add_of_nonneg_left (position_nonneg _ _ hx))

structure Close (p : Rows (Fin k)) (x v : Fin k → ℝ) (s D : ℝ) (n : ℕ) : Prop where
  shift : s = p.jump x ⬝ᵥ v
  bound : |s| ≤ D
  miss : share (good p x v s)ᶜ (base x) ≤ D
  size : ∀ u ∈ eligible p v, (u.length:ℝ) ≤ D*n

variable {D : ℝ}

theorem Close.limit (H : Close p x v s D n) (h : Rail p w)
    (hx : ∀ i, 0 < x i) (hp : 0 < period p w x)
    (hn : D < n * period p w x) (ht : n * period p w x ≤ x w)
    (hu : u ∈ eligible p v) :
    (visits w u : ℝ) ≤ 1+D := by
  have hd := (abs_nonneg _).trans H.bound
  have hw : 0 < x w := hx w
  rw [← mul_le_mul_iff_left₀ hw]
  have hi := visits_lower h hx u
  rw [cost,jump_eq h.ok hu.2,← H.shift] at hi
  refine hi.trans ?_
  rw [add_mul,one_mul]
  refine add_le_add (((le_abs_self s).trans H.bound).trans (hn.le.trans ht)) ?_
  exact (mul_le_mul_of_nonneg_right (H.size _ hu) hp.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht hd)

end Mosaic

end PMix.Fixed
