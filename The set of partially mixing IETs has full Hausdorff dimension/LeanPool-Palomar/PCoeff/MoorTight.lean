module

public import PCoeff.MoorFits

/-! # Successive replacement by narrow linear projections -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}


def Free (D : ProbeSpace k) (S : Finset (Fin k)) :=
  ∀ v z : Space k, (∀ m, m ∉ S → v m = z m) → D v = D z

theorem free_empty (D : ProbeSpace k) : Free D ∅ := by
  intro v z hv
  rw [show v = z by exact funext fun m ↦ hv m (by simp)]

theorem Fits.tighten (h : Fits p w G Y S) (hd : D (Pi.single i 1) = 1)
    (hf : Free D S) (hr : restricts p w G D K) :
    Fits p w G (Function.update Y i K) (insert i S) := by
  obtain ⟨P,hP,he,hb⟩ := h
  refine ⟨(reflect i D).comp P,by rw [LinearMap.det_comp,abs_mul,hP,reflect_det hd,mul_one],?_,?_⟩
  · intro m hm z
    simp only [Finset.mem_insert,not_or] at hm
    rw [LinearMap.comp_apply,reflect_at,ite_eq_right hm.1,he m hm.2]
  intro x z hg m
  rw [LinearMap.comp_apply,reflect_at]
  by_cases hi : m = i
  · subst m
    rw [ite_eq_left rfl,abs_neg,hf _ z (fun l hl ↦ he l hl z),Function.update_self]
    exact hr x z hg
  rw [ite_eq_right hi,Function.update_of_ne hi]
  exact hb x z hg m

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
