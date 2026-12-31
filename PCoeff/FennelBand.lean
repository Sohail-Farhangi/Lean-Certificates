module

public import PCoeff.DellObstruction

/-! # A terminal column with room to use both shifts on one of two copies -/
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


namespace Fennel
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

open Dell Dune


def band (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) (d : ℝ) :=
  Ico (R p x l+x l-3*d) (∑ i, x i)

structure Setting (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) (d : ℝ) : Prop where
  valid : p.Valid
  pos : ∀ i, 0 < x i
  last : Terminal p.top l
  positive : 0 < d
  lower : 4*d ≤ |p.jump x l|
  upper : |p.jump x l|+4*d ≤ x l

theorem Setting.end_eq (h : Fennel.Setting p x l d) :
    L p x l+x l = ∑ i, x i := h.last.total h.valid.1 (fun i ↦ (h.valid.2.2 i).1) x

theorem Setting.sign (h : Fennel.Setting p x l d) : |p.jump x l| = L p x l-R p x l := by
  have hh := piece_subset_base h.valid.2.1 (fun m ↦ (h.valid.2.2 m).2) h.pos l
  have ht : R p x l + x l ≤ ∑ i, x i := by
    by_contra! hn
    have hs : ∑ i, x i ∈ piece p.bottom x l :=
      ⟨(hh (show R p x l ∈ piece p.bottom x l from
        ⟨le_rfl,lt_add_of_pos_right _ (h.pos l)⟩)).2.le,hn⟩
    exact (hh hs).2.false
  rw [show p.jump x l = R p x l-L p x l from rfl,
    abs_of_nonpos (by linarith only [h.end_eq,ht] : R p x l-L p x l ≤ 0),neg_sub]

theorem Setting.whole (h : Fennel.Setting p x l d) :
    band p x l d ⊆ piece p.top x l := by
  intro a ha
  exact ⟨by change L p x l ≤ a; linarith only [ha.1,h.sign,h.upper,h.positive],
    ha.2.trans_le h.end_eq.symm.le⟩

theorem Setting.crop (h : Fennel.Setting p x l d) : Dell.rim p x l ⊆ band p x l d :=
  Ico_subset_Ico_left (by linarith only [h.positive])

theorem Setting.shift (h : Fennel.Setting p x l d) (ha : a ∈ band p x l d) :
    p.iet x a = a-|p.jump x l| := by
  have hh := h.whole ha
  have hu : a-L p x l ∈ Ico 0 (x l) :=
    ⟨sub_nonneg.mpr hh.1,by linarith only [hh.2]⟩
  have he := h.valid.iet_offset h.pos l hu
  rw [add_sub_cancel] at he
  rw [h.sign,he]
  unfold R L
  ring

end Fennel
end Riding
end Defect
end PMix.Fixed
