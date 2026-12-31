module

public import PCoeff.DuneMarked
public import PCoeff.DuneContract

/-! # A large terminal target with density at the shift scale -/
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


namespace Dune
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [IsFiniteMeasure μ]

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


theorem target (Z : Floor W p x z d P) (hA : Calibrated Z hm K) (hK : 0 ≤ K)
    (he : error W s t ≤ e) (hpos : 0 < (N:ℝ)*|s|) (hb : 16*(N*|s|) ≤ x l)
    (hh : 32*K*N*e ≤ x l*height p z l) :
    ∃ D, Target W P p x l s t N D ∧ MeasurableSet D ∧ D ⊆ piece p.top x l ∧
      x l ≤ 2*volume.real D := by
  let G := openBases W P s t N
  have h : 16*share Gᶜ (middle (L p x l) (x l) (N*|s|)) ≤ x l := by
    apply le_of_mul_le_mul_right _ (Z.high l)
    unfold G
    linarith only [Dune.marked Z hA hK l s t N,hh,
      mul_le_mul_of_nonneg_left he (show 0 ≤ K*N by positivity)]
  obtain ⟨D,hD,hs,ht,hw⟩ := thick_middle (open_meas (hm:=hm) W s t N) hpos hb h
  have hg (a : ℝ) (ha : a ∈ D) : room (x l) (N*|s|) (a-L p x l) := by
    have hr := room_of_mem (hs ha).2
    constructor <;> linarith only [hpos,hr.1,hr.2]
  refine ⟨D,?_,hD,?_,hw⟩
  · intro a ha
    refine ⟨a-L p x l,⟨⟨hg a ha,?_⟩,room_of_mem (hs ha).2,?_⟩,by ring⟩
    · rw [add_sub_cancel]
      exact (hs ha).1
    intro E hE hd
    rw [add_sub_cancel]
    have h₀ : 0 ≤ L p x l := position_nonneg _ _ Z.widths
    have h₁ : |(N:ℝ)*s| = N*|s| := by rw [abs_mul,Nat.abs_cast]
    rw [← h₁] at ht ⊢
    exact ht.bound hD ha (by rw [h₁]; linarith only [h₀,(hg a ha).1]) hE hd
  intro a ha
  change a ∈ Ico (L p x l) (L p x l+x l)
  constructor <;> linarith only [(hg a ha).1,(hg a ha).2,hpos]

end Dune
end Riding
end Defect
end PMix.Fixed
