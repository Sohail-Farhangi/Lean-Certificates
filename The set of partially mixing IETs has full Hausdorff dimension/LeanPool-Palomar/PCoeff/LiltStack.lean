module

public import PCoeff.LiltSlide
public import PCoeff.GustCopies
public import PCoeff.GustRepeats

/-! # The union of translated counterexamples in disjoint bands -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Lilt
open Prism Harbor Traverse Traverse.Region PMix.Fixed.Order
variable {M N : ℕ} {g e E : ℝ} {B C : List (Fin k)}


open Defect.Riding

def stacked (G : Set ℝ) (g a : ℝ) (M : ℕ) :=
  (· + -(g+a)) ⁻¹' Gust.copies G g M

theorem total (hp : G ⊆ strip p x i g e) (hG : MeasurableSet G) (hg : 0 ≤ g)
    (a : ℝ) (M : ℕ) : volume.real (stacked G g a M) = M*volume.real G := by
  have hh : G ⊆ Ico (L p x i-g+|e|) (L p x i-g+|e| + g) := by
    rw [show L p x i-g+|e|+g = L p x i+|e| by ring]
    exact hp
  rw [stacked,measureReal_def,measure_preimage_add_right]
  exact Gust.copies_size hG hh hg _

theorem unstack (ht : t ∈ stacked G g b M) (hg : 0 ≤ g) (hm : M*g ≤ a/2) :
    ∃ v ∈ G, ∃ n : ℕ, 1 ≤ n ∧ n*g ≤ a/2 ∧ t = v+n*g+b := by
  obtain ⟨m,hm',he⟩ := Set.mem_iUnion₂.mp (show t + -(g+b) ∈ Gust.copies G g M from ht)
  have h : (m:ℝ)+1 ≤ M := by exact_mod_cast Finset.mem_range.mp hm'
  refine ⟨t + -(g+b) + -(m*g),he,m+1,Nat.succ_pos _,?_,?_⟩
  · rw [Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_right h hg).trans hm
  rw [Nat.cast_succ]
  ring

end Lilt
end RankBand
end PMix.Fixed
