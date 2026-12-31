module

public import PCoeff.TroveChoose

/-! # A large sweep and a second one on a different label -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


namespace Trove
variable {F₀ : Fin k → ℝ}


theorem RegionAt.weaken (h : RegionAt p l x z D T w a) (h₀ : b ≤ a) :
    RegionAt p l x z D T w b := by
  obtain ⟨q,v,y,j,hl,hv,hw,he,hd,hg,hu,ht,ha⟩ := h
  exact ⟨q,v,y,j,hl,hv,hw,he,hd,hg,hu,ht,h₀.trans_lt ha⟩

theorem pair (h : Walk p l r) (hp : p.Valid) (hw : Widths l x y)
    (hg : Guard D T p l x z) (hd : 0 < D) (ht : 0 < T)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : cap k D T + k*a < purse D T x (height p z) - purse D T y (height r (undo l z)))
    (h₂ : cap k D T + (k*b+c) < purse D T x (height p z) - purse D T y (height r (undo l z)))
    (h₃ : ∀ i, ¬ RegionAt p l x z D T i c) :
    ∃ i j, i ≠ j ∧ RegionAt p l x z D T i a ∧ RegionAt p l x z D T j b := by
  obtain ⟨i,hi⟩ := Trove.choose h hp hw hg hd ht (F₀:=fun _ ↦ a)
    (fun _ ↦ ha) (by simpa using h₁)
  let F : Fin k → ℝ := fun j ↦ b + if j = i then c else 0
  have hF (j) : 0 ≤ F j := add_nonneg hb (by split; exact hc; exact le_rfl)
  have hs : ∑ j, F j = k*b+c := by simp [F,Finset.sum_add_distrib]
  obtain ⟨j,hj⟩ := Trove.choose h hp hw hg hd ht hF (by rwa [hs])
  by_cases hh : i = j
  · subst j
    exact (h₃ i (hj.weaken (by simp [F,hb]))).elim
  exact ⟨i,j,hh,hi,hj.weaken (by simp [F,Ne.symm hh])⟩

end Trove
end Bank
end Traverse
end PMix.Fixed
