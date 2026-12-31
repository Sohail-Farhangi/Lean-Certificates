module

public import PCoeff.AxisNegligible
public import PCoeff.AxisSlice

/-! # Splitting over all possible profile choices without multiplicity -/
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


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}

variable {l r : ℕ × ℕ} {f g : ℝ → ℝ} {U V : ℝ → Prop}

variable {Ω : Type*} [MeasurableSpace Ω] {H : Ω → ℝ} {H₁ H₂ : Ω → ℝ}
    {B₁ B₂ : Ω → Prop} {γ : ℝ → Ω}
variable {J J₁ J₂ G₁ : Ω → Set ℝ}
open Defect.Riding PMix.Zip
variable {Z₁ X₁ : Ω → Fin k → ℝ}

open Plume
variable {P : Plan k}

variable {F : ℝ → Set (Joint k)}


open Dock

theorem cover (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (ha : 0 < a) (hK : 1 ≤ K) (H : Finset (Plan k))
    (h : ∀ P, Tests P K F)
    (hs : ∀ u, 0 < u → ∀ y ∈ F u, y ∈ Dock.region p (Cavity.compacted p i (a*u)) (readWidth i) ∨
      ∃ P ∈ H, y ∈ cap P p K u) : Limit F := by
  induction H using Finset.induction_on generalizing F with
  | empty =>
    exact negligible hp ho ha (i:=i) fun u hu y hy ↦ (hs u hu y hy).resolve_right (by simp)
  | @insert P H _ ih =>
    have hc (Q) := cap_tests Q P p K
    refine Limit.assemble (G:=cap P p K)
      (((h P).mask (hc P)).meas (zero_lt_one.trans_le hK))
      (slice hp ho hK ((h P).mask (hc P)) fun _ _ ↦ inter_subset_right) ?_
    apply ih (fun Q ↦ (h Q).remove (hc Q))
    rintro u hu y ⟨hy,hp'⟩
    rcases hs u hu y hy with he|⟨Q,hq,hv⟩
    · exact Or.inl he
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact (hp' hv).elim
    exact Or.inr ⟨Q,hq,hv⟩

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
