module

public import PCoeff.LochRefute
public import PCoeff.LochQualified

/-! # A finite record of all useful subset sums -/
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

namespace Loch
variable {I F Z H₀ : Finset (Fin k)} {b₀ B₀ : ℝ}

variable {N : ℕ} {L : Tags k N}


abbrev Record (k : ℕ) := Finset (Fin k) × Finset (Finset (Fin k)) ×
  Finset (Finset (Fin k)) × (Fin k → Finset (Finset (Fin k)))

def picture (p : Rows (Fin k)) (w : Fin k) (x z : Space k) (a : ℝ) :=
  Finset.univ.filter (fun S : Finset (Fin k) ↦ |gather S z| * x w ≤ a * (height p z ⬝ᵥ x))

def snapshot (p : Rows (Fin k)) (w : Fin k) (x z Q : Space k) (R u : ℝ) : Record k :=
  (near u Q,picture p w x z R,picture p w x z (R*u),fun m ↦ picture p w x z (R*Q m))

structure Window (p : Rows (Fin k)) (i j : Fin k) (x z Q : Space k) (R u : ℝ) : Prop where
  pos : ∀ m, 0 < Q m
  pivot : 0 < x i
  area : 0 < height p z ⬝ᵥ x
  horizontal : ∀ m, |x m| * Q m ≤ size (outer i j) R u m * x i
  vertical : ∀ m, |z m| * x i ≤ R * Q m * (height p z ⬝ᵥ x)
  test : Qualified p i x z Q R u

def cell (p : Rows (Fin k)) (i j : Fin k) (R u : ℝ) (r : Record k) (L : Tags k N) :=
  {a : Joint k | ∃ Q, Window p i j a.1 a.2 Q R u ∧ snapshot p i a.1 a.2 Q R u = r ∧
    Graded L (scaled r.1 u Q)}

theorem picture_mem :
    S ∈ picture p w x z a ↔ |gather S z| * x w ≤ a * (height p z ⬝ᵥ x) := by
  simp [picture]

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
