module

public import PCoeff.PlumeChart

/-! # Horizontal Jacobian and the free-label count -/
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
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

namespace Plume
open Cavity
variable {D : ProbeSpace k}

namespace Plan
variable (P : Plan k)

theorem size : P.rare.card + (P.rest.card + 1) = k-1 := by
  have hk : 2 ≤ k := by
    have h := Finset.card_le_univ ({P.main,P.win} : Finset (Fin k))
    rwa [Finset.card_pair P.ne,Fintype.card_fin] at h
  have ho : P.outer.card = k-2 := by
    rw [outer,Finset.card_erase_of_mem (by simp [P.ne]),Finset.card_erase_of_mem
      (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  rw [rest,Finset.card_sdiff_of_subset P.rare_sub]
  have := Finset.card_le_card P.rare_sub
  omega

theorem expand_det (a t : ℝ) :
    LinearMap.det (P.expand a t) = 2*a^(k-1)*t^P.rare.card := by
  have he (m : Fin k) : P.horizontal a t m =
      (if m = P.win then 2 else 1) * (if m ∉ ({P.win} : Finset (Fin k)) then a else 1) *
        (if m ∈ P.rare then t else 1) := by
    by_cases h : m = P.win
    · subst m; simp [horizontal,P.clear]
    by_cases hh : m ∈ P.rare <;> simp [horizontal,h,hh]
  have hn : Finset.univ.filter (fun m ↦ m ∉ ({P.win} : Finset (Fin k))) =
      ({P.win} : Finset (Fin k))ᶜ := by ext; simp
  rw [expand,LinearMap.det_toLin',Matrix.det_diagonal]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_ite_eq',← Finset.prod_filter,
    ← Finset.prod_filter,Finset.prod_const,Finset.prod_const,hn,Finset.card_compl,Fintype.card_fin,
    Finset.card_singleton]
  simp

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
