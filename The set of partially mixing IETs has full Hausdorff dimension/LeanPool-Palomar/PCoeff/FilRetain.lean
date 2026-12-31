module

public import PCoeff.FilSame
public import PCoeff.FilSplit

/-! # Transporting both early profiles past winners of sufficient width -/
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


theorem retained (L : Loop q i w) (h : Walk p l q) (hp : p.Valid) (hf : Start p)
    (hw : Widths l x X) (hl : 2*X i < X w)
    (h₀ : ∀ m, 0 < height q v m)
    (hb : ∀ m, m ≠ j → X i ≤ X m) (hj : ∀ f ∈ l, f.winner ≠ j)
    (ht : t ∈ Icc 0 (X i)) (m : Fin k) :
    headMass (good p x (pole l w) (-X i)) p.top x m t = (if m = w then t else 0) ∧
    headMass (good p x (pole l w) (-X i)) p.bottom x m t = (if m = i then t else 0) := by
  induction h generalizing x with
  | nil =>
    have hx := hw.1
    rw [hw.2] at hx ⊢
    rw [show pole [] w = Pi.single w 1 by
      simp only [pole,product,List.map_nil,List.prod_nil,one_mulVec]]
    obtain ⟨A,ha⟩ := L.top
    rw [good_one hp hf.simple ha h₀ hx (L.jump X) (hx i).le]
    exact loop_heads L hx (by linarith only [hx i,hl]) ht m
  | @cons p r q e l he h ih =>
    obtain ⟨Y,hs,hw⟩ := hw
    have hh := unchanged he h hp hf hs hw (L.jump X) ((h.width_iff.mp hw).1 i)
      hl ht.2 ((hb _ (hj e List.mem_cons_self)).trans (width_mono hw _)) m
    rw [hh.1,hh.2]
    exact ih L (he.valid hp) (hf.after (.cons he (.nil _))) hw h₀
      (fun f hf ↦ hj f (List.mem_cons_of_mem _ hf))

end Strand

end Hinge

end Prism
end PMix.Fixed
