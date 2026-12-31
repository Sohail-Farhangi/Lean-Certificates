module

public import PCoeff.DuneInitial

/-! # A terminal width coefficient counts landings on a whole suffix -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed









namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}


namespace Dell
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}

variable {j₁ j₂ : ℤ} {s₂ t₁ t₂ : ℝ}

open Traverse.Bank Chime

open Prism.Hinge.Strand.Gate.Bay
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}

open Ferry
variable {a₃ a₄ : ℝ} {n₁ n₂ n₃ : ℕ}

variable {S D I B₀ : Set ℝ} {L₀ : List (Fin k)}

variable {T Y : ℝ → ℝ}

open Firth
variable {E : Set ℝ} {s₃ c₃ a₅ : ℝ}

open Strait Alto Prism.Shape Return Thread Mosaic
variable {r₁ : Rows (Fin k)} {M₃ : List (Arrow (Fin k))}

open Ria Fjord

open Weir
variable {ε : ℝ}


def rim (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) :=
  Ico (R p x l+x l) (∑ i, x i)

def letter (p : Rows (Fin k)) (i : Fin k) :=
  vector (prior i p.bottom) - vector (prior i p.top)

theorem letter_grid (p : Rows (Fin k)) (i : Fin k) : Grid (letter p i) :=
  (vector_grid _).sub (vector_grid _)

theorem letter_value (p : Rows (Fin k)) (x : Fin k → ℝ) (i : Fin k) :
    x ⬝ᵥ letter p i = p.jump x i := by
  rw [letter,dotProduct_sub,prior_span,prior_span]
  rfl

theorem land (hp : p.Valid) (hx : ∀ i, 0 < x i) (hl : Terminal p.top l)
    (hu : u ∈ Ico 0 (x i)) :
    letter p i l = (Dell.rim p x l).indicator (fun _ ↦ (1:ℝ)) (R p x i+u) := by
  have ha : L p x i+u ∈ piece p.top x i := cell_piece hu
  have hb : R p x i+u ∈ piece p.bottom x i := ⟨le_add_of_nonneg_right hu.1,add_lt_add_right hu.2 _⟩
  have h₁ := piece_subset_base hp.1 (fun m ↦ (hp.2.2 m).1) hx i ha
  have h₂ := piece_subset_base hp.2.1 (fun m ↦ (hp.2.2 m).2) hx i hb
  rw [letter,Pi.sub_apply]
  rcases eq_or_ne i l with rfl|hi
  · rw [Barrier.prior_check hp.1 (fun m ↦ (hp.2.2 m).1) hx,
      Barrier.prior_check hp.2.1 (fun m ↦ (hp.2.2 m).2) hx,
      indicator_of_notMem (show R p x i+u ∉ Dell.rim p x i from fun h ↦ hb.2.not_ge h.1)]
    simp
  have hc := hl.total hp.1 (fun m ↦ (hp.2.2 m).1) x
  have hd := (Keel.side hp.1 (fun m ↦ (hp.2.2 m).1) hx ha hi).resolve_right
    (fun h ↦ h₁.2.not_ge (hc.symm.le.trans h.2))
  rw [hd.1,sub_zero]
  rcases Keel.side hp.2.1 (fun m ↦ (hp.2.2 m).2) hx hb hi with h|h
  · rw [h.1,indicator_of_notMem (show R p x i+u ∉ Dell.rim p x l from fun h' ↦
      h.2.not_ge ((le_add_of_nonneg_right (hx l).le).trans h'.1))]
  rw [h.1,indicator_of_mem (show R p x i+u ∈ Dell.rim p x l from ⟨h.2,h₂.2⟩)]

end Dell
end Riding
end Defect
end PMix.Fixed
