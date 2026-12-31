module

public import PCoeff.GateCanopy
public import PCoeff.PlumeMeas

/-! # Covering failure of the simultaneous width test on bounded bins -/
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

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}



theorem bounded_bin (k n : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ bins k n, ∑ i, y.1 i ≤ R ∧ ∀ i, |y.2 i| ≤ R := by
  let c : ℝ := 8*2^((k+1)*(n+1))
  have hc : 0 < c := by unfold c; positivity
  have hl {s : ℝ} {v : Fin ((k+1)*(n+1))} (h : Cavity.Band s v) :
      |s| ≤ c := h.high.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) v.isLt.le) (by norm_num))
  refine ⟨k*c+c,by positivity,?_⟩
  rintro y ⟨v,hv,_⟩
  have ht : ∑ i, y.1 i ≤ ∑ _ : Fin k, c :=
    Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hl (hv i).1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  exact ⟨ht.trans (le_add_of_nonneg_right hc.le),
    fun i ↦ (hl (hv i).2).trans (le_add_of_nonneg_left (by positivity))⟩

def Noisy (p : Rows (Fin k)) (Q u : ℝ) (y : Joint k) :=
  (∀ i, 0 < y.1 i) ∧ ¬Calm p (Hazard.rangeAt Q u) (Hazard.thin u) y.1

theorem enclose (hK : 0 < K) (hu : 0 < u) (hR : 0 < R)
    (hx : ∑ i, x i ≤ R) (hz : ∀ i, |z i| ≤ R)
    (hb : Noisy p Q u (P.chart (Axis.width η u) (Axis.tilt K η u) (x,z))) :
    (x,z) ∈ canopy p P R K Q η u := by
  obtain ⟨τ,hτ⟩ := not_calm hb.2
  exact mem_iUnion.mpr ⟨τ,Hazard.Span.inside_cap (Axis.width_pos η hu)
    (Axis.tilt_pos η hK hu) hR hb.1 hx hz hτ⟩

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
