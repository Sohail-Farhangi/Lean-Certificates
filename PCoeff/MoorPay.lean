module

public import PCoeff.MoorBound
public import PCoeff.MoorTight

/-! # Charging a box by a prescribed relative improvement -/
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


def Billed (p : Rows (Fin k)) (w : Fin k) (G : Set (Joint k)) (X V₀ : Space k)
    (S : Finset (Fin k)) (b : ℝ) :=
  ∃ Y : Space k, (∀ m, 0 < Y m) ∧ (∀ m, m ∉ S → Y m = V₀ m) ∧ Fits p w G Y S ∧ expense X Y ≤ b

theorem Billed.small (h : Billed q w G X V₀ S b) (C : Cut p E J) (hs : Standard p)
    (hc : Clean (E++J)) (hq : Reach p q) (hx : ∀ m, 0 ≤ X m)
    (hw : ∀ x z, (x,z) ∈ G → ∀ m, |x m| ≤ X m*x w) :
    Small p E J (reached p q E J G) b := by
  obtain ⟨Y,hy,_,hf,he⟩ := h
  exact (hf.bound C hs hc hq hx hy hw).weaken he

theorem Billed.pay (h : Billed p w G X V₀ S b) (hi : i ∉ S) (hd : D (Pi.single i 1) = 1)
    (hf : Free D S) (hr : restricts p w G D K) (hk : 0 < K) :
    Billed p w G X V₀ (insert i S) (b * (K / V₀ i)) := by
  obtain ⟨Y,hy,ho,hg,he⟩ := h
  refine ⟨_,upd_pos hy i hk,?_,hg.tighten hd hf hr,?_⟩
  · intro m hm
    simp only [Finset.mem_insert,not_or] at hm
    rw [Function.update_of_ne hm.1,ho m hm.2]
  have hh := expense_update X Y i (K / V₀ i)
  have hv : 0 < V₀ i := (hy i).trans_eq (ho i hi)
  rw [ho i hi,mul_div_cancel₀ _ hv.ne'] at hh
  rw [hh]
  exact mul_le_mul_of_nonneg_right he (div_pos hk hv).le

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
