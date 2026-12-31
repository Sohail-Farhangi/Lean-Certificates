module

public import PCoeff.BasinFamily

/-! # Finite set of boxes accounting for all short words on all pairs -/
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


abbrev Letters (k : ℕ) := {a : Fin k × Fin k // a.1 ≠ a.2}
abbrev Tail (k : ℕ) := {W : List (Fin k) // W.length < 2*k}
abbrev Index (p : Rows (Fin k)) := Charts p × Letters k × Fin k × Tail k

instance (k : ℕ) : Finite (Tail k) := (Grouping.words_finite (ι:=Fin k) (2*k)).to_subtype

def outer (i j : Fin k) := (Finset.univ.erase i).erase j

theorem count (h : i ≠ j) (o : Fin k) :
    (outer i j).card + ({o} : Finset (Fin k)).card = k-1 := by
  have h₀ := Finset.card_le_univ ({i,j} : Finset (Fin k))
  rw [Finset.card_pair h,Fintype.card_fin] at h₀
  rw [outer,Finset.card_erase_of_mem (by simp [h.symm]),Finset.card_erase_of_mem
    (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,Finset.card_singleton]
  omega

def brief (I : Index p) : Frame p where
  chart := I.1.val
  reach := I.1.property
  w := I.2.1.val.1
  P := reflect I.2.2.1 (probe I.2.2.2.val I.2.2.1)
  unit := reflect_det (probe_one ..)
  horizontal := outer I.2.1.val.1 I.2.1.val.2
  vertical := {I.2.2.1}
  count := count I.2.1.property _

def briefHits (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) (R u : ℝ) :=
  family (brief (p:=p)) E J R u

theorem brief_negligible (C : Cut p E J) (hs : Standard p) (hc : Clean (E++J)) (hr : 0 ≤ R) :
    Tendsto (fun u ↦ (pairedLaw p E J).real (briefHits p E J R u) / scale k u)
      (𝓝[>] 0) (𝓝 0) :=
  negligible brief C hs hc hr

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
