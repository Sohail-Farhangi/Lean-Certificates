module

public import PCoeff.MoorReady

/-! # Terminal volume certificates independent of the order of pivots -/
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


def Paid (p : Rows (Fin k)) (w : Fin k) (G : Set (Joint k)) (X V₀ : Space k) (b : ℝ) :=
  ∃ S, Billed p w G X V₀ S b

theorem Billed.paid (h : Billed p w G X V₀ S b) (he : b ≤ c) : Paid p w G X V₀ c := by
  obtain ⟨Y,hy,hf,hg,hb⟩ := h
  exact ⟨S,Y,hy,hf,hg,hb.trans he⟩

theorem Billed.finish (h : Billed p w G X V₀ S b) : Paid p w G X V₀ b :=
  ⟨S,h⟩

def Beam (p : Rows (Fin k)) (w : Fin k) (G : Set (Joint k)) (A : List (Fin k)) (a : ℝ) :=
  ∀ m ∈ A, ∀ S : Finset (Fin k), (∀ n ∈ A, n ∉ S) → Ready p w G m S a

theorem Beam.base (h : Beam p w G A a) (hm : m ∈ A) :
    Ready p w G m ∅ a := h m hm ∅ (by simp)

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
