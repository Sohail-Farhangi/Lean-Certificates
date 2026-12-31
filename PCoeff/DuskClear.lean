module

public import PCoeff.DuskMixed
public import PMix.Ends

/-! # Excluding all post-victory cancellations along a bounded path -/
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

namespace Dusk
variable {S : Finset (Fin k)} {δ D : ℝ}

def Clear (p : Rows (Fin k)) (l : List (Arrow (Fin k))) (x : Fin k → ℝ) (δ : ℝ) :=
  ∀ M e N, l = M ++ [e] ++ N → ∀ q y, Walk p (M++[e]) q → Widths (M++[e]) x y →
    ∀ i j, y ∉ Hazard.Span.strip (diff q e.side i j) e.winner e.loser δ

theorem clear_of (hD : Speed.length l ≤ D)
    (ha : ∀ r, Reach p r → ∀ σ i j, x ∉ Hazard.Span.alarm (diff r σ i j) p D δ) :
    Clear p l x δ := by
  rintro M e N rfl q y h hw i j hy
  obtain ⟨hh,he⟩ := h.width_iff.mp hw
  refine ha q ⟨_,h⟩ e.side i j ⟨M,e,⟨q,h⟩,(Speed.length_mono (M++[e]) N).trans hD,
    ⟨y,hh,he.symm⟩,?_⟩
  rwa [he,cancel' h]

theorem Clear.tail (hc : Clear p (e::l) x δ) (he : Step p e q)
    (hw : WidthStep e x y) : Clear q l y δ := by
  rintro M f N rfl r v h hv i j
  exact hc (e::M) f N rfl r v (.cons he h) ⟨y,hw,hv⟩ i j

theorem Clear.block (hc : Clear p (e::l) x δ) (he : Step p e q)
    (hp : p.Valid) (hw : WidthStep e x y)
    (hi : e.winner ∈ S) (hj : e.loser ∉ S)
    (h : Close q y S b) (hb : k*b ≤ δ*y e.loser) : False := by
  obtain ⟨m,n,hm⟩ := mixed he hp hw hi hj h hb
  exact hc [] e l rfl q y (.cons he (.nil _)) ⟨y,hw,(he.width_iff.mp hw).1,rfl⟩ m n hm

end Dusk

end Strand

end Hinge

end Prism
end PMix.Fixed
