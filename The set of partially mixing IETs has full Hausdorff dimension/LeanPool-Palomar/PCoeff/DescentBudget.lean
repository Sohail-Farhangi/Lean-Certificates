module

public import PCoeff.WheelLift
public import PCoeff.TrailCuts
public import PCoeff.Visibility

/-! # The height budget for reverse paths with restricted winners -/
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

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

open Speed

theorem budget (h : Step p e q) (hp : p.Valid) (z : Fin k → ℝ) :
    total q z = total p (e.matrix ℝ *ᵥ z) + height p (e.matrix ℝ *ᵥ z) e.winner := by
  rw [total_eq,total_eq,height_step (signed h hp _),gain_matrix]
  simp [gain,Finset.sum_add_distrib,Finset.sum_ite_eq']

def Leading (S : Finset (Fin k)) (p : Rows (Fin k)) (i : Fin k) : Prop :=
  ∃ A B, p.top = A ++ i::B ∧ ∀ m ∈ A, m ∉ S

theorem leading (hp : p.Valid) (hs : S.Nonempty) : ∃ i ∈ S, Leading S p i := by
  obtain ⟨j,hj⟩ := hs
  obtain ⟨A,i,B,he,hi,ha⟩ := first_gap (A:=p.top) (S:=Sᶜ)
    ⟨j,(hp.2.2 j).1,by simpa⟩
  exact ⟨i,by simpa using hi,A,B,he,fun m hm ↦ Finset.mem_compl.mp (ha m hm)⟩

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
