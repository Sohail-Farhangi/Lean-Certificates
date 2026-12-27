module
public import Revision.XIPrime
public import Revision.XIFirst

/-! Dividing out one collision preserves all unconnected normal-derivative relations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

theorem away_wall {l : I} (hl : l ≠ i) (hl' : l ≠ j) (k : ℕ) :
    pderiv l (wall i j ^ k) = 0 := by
  rw [pderiv_pow,wall,map_sub,pderiv_X_of_ne hl.symm,pderiv_X_of_ne hl'.symm,sub_zero,mul_zero]

theorem away_collision {l s : I} (hne : l ≠ s)
    (hl : l ≠ i) (hl' : l ≠ j) (hs : s ≠ i) (hs' : s ≠ j) (hij : i ≠ j) (k : ℕ)
    (h : wall l s ∣ transverse m l s (wall i j ^ k * p)) :
    wall l s ∣ transverse m l s p := by
  classical
  have he : transverse m l s (wall i j ^ k * p) = wall i j ^ k * transverse m l s p := by
    simp only [transverse,pderiv_mul,away_wall hl hl',away_wall hs hs']
    ring
  rw [he] at h
  refine ((prime_wall hne).dvd_or_dvd h).resolve_left ?_
  intro hd
  have hk := (prime_wall hne).dvd_of_dvd_pow hd
  rw [zero_on_wall,wall,diagonal,map_sub,rename_X,rename_X] at hk
  simp only [merge,Ne.symm hl,Ne.symm hl',↓reduceIte] at hk
  exact wall_ne hij hk


end Katznelson.Substitutions
end
