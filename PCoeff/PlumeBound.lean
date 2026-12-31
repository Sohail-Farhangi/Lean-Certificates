module

public import PCoeff.PlumeAssigned
public import PCoeff.PlumeBins

/-! # Measure bounds uniform over the parameter on each fixed profile -/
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

variable {f g : Fin k → ℕ} {N₀ : ℕ}

variable {P : Plan k}

def fitsChart (P : Plan k) (p : Rows (Fin k)) (t : ℝ) :=
  {y : Joint k | P.Trim p t y.1 y.2}

theorem cover_pack (P : Plan k) (p : Rows (Fin k)) (ht : 0 < t) (n : ℕ) :
    fitsChart P p t ∩ bins k n ⊆ P.pack p t n := by
  rintro a ⟨h,⟨v,hv,he⟩⟩
  refine mem_iUnion.mpr ⟨v,?_⟩
  exact Plan.Trim.assigned (f:=fun m ↦ (v.1 m).val) (g:=fun m ↦ (v.2 m).val) h ht
    (fun m ↦ (hv m).1) (fun m ↦ (hv m).2) he

theorem bins_bound (P : Plan k) (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (ht : 0 < t) (hu : t ≤ 1) (n : ℕ) :
    volume (fitsChart P p t ∩ bins k n) ≤ ENNReal.ofReal (cost k n) :=
  (measure_mono (cover_pack P p ht n)).trans (P.pack_bound hp ho ht hu n)

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
