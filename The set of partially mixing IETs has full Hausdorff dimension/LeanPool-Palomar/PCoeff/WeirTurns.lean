module

public import PCoeff.RiaHit
public import PCoeff.SoundInitial
public import PCoeff.FjordLimit
public import PCoeff.KeelPower

/-! # A return with zero coefficient is an integral number of turns -/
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


namespace Weir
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


theorem turns (Z : Floor W p x z d P)
    (hx : Independent x) (hm : Mute x l (v-u))
    (hu : u ∈ Ico 0 (x l)) (hv : v ∈ Ico 0 (x l)) (ht : 0 ≤ t)
    (he : W.V.move t (P (L p x l+u) 0) = P (L p x l+v) 0) :
    ∃ n : ℕ, v-u = n*p.jump x l := by
  have ha : L p x l+u ∈ piece p.top x l := cell_piece hu
  obtain ⟨V,o,b,hb,ho,ht'⟩ := Riding.rise Z
    (piece_subset_base Z.valid.1 (fun j ↦ (Z.valid.2.2 j).1) Z.widths l ha) ht l
  let w := b-L p x o
  have hw : w ∈ Ico 0 (x o) := ⟨sub_nonneg.mpr ho.1,sub_lt_iff_lt_add'.mpr ho.2⟩
  have h₁ : P (L p x o+w) (t-Edge.cost (height p z) V) = P (L p x l+v) 0 := by
    rw [show L p x o+w = b by unfold w; ring,← Riding.climb Z hb,add_sub_cancel,
      show t = 0+t by ring,← Z.up,he]
  obtain ⟨rfl,h₂,_⟩ := coords Z hw hv ht' ⟨le_rfl,Z.high _⟩ h₁
  have he' : b = L p x o+v := by unfold w at h₂; linarith only [h₂]
  rw [he'] at hb
  have hv' : p.jump x ⬝ᵥ vector V = v-u := by
    linarith only [Edge.endpoint Z.valid Z.widths hb]
  have hh := hm.entry hx (grid_height p (vector_grid V))
    (by rwa [dotProduct_comm,← Arc.dual Z.valid])
  obtain ⟨β,hβ⟩ := Sound.direction (L p x o) (R p x o)
  have h := (Keel.tally Z.valid Z.widths hβ hb).2 (by
    rw [hh,mul_zero,zero_add,mark_zero β ha,mark_zero β (cell_piece hv)]) ha
  rw [h,dotProduct_smul,dotProduct_single,mul_one,smul_eq_mul] at hv'
  exact ⟨_,hv'.symm⟩

end Weir
end Riding
end Defect
end PMix.Fixed
