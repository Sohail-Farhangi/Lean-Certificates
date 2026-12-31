module

public import PCoeff.FjordBase
public import PCoeff.FjordTrace

/-! # Keeping a whole interval aligned up to a later base -/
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


namespace Fjord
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


def Straight (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (l : Fin k) (r₀ : Rows (Fin k)) (a₀ : Fin k → ℝ) (j : Fin k)
    (u v w r : ℝ) :=
  ∀ a ∈ Icc u v, w+(a-u) ∈ Ico (0:ℝ) (a₀ j) →
    W.V.move r (P (L p x l+a) 0) = P (L r₀ a₀ j+(w+(a-u))) 0

theorem straighten (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (hx : Independent x)
    (hg : 4*|p.jump x l| ≤ x l) (hf : Facing β (L p x l) (R p x l))
    (hu : u ∈ lane p x l) (hv : v ∈ lane p x l) (huv : u ≤ v)
    (ha : a ∈ Ico 0 (a₀ j)) (hr : 0 ≤ r)
    (hc : Ledger P p x z l β (P (L p x l+u) 0) (P (L r₀ a₀ j+a) 0) c)
    (he : W.V.move r (P (L p x l+u) 0) = P (L r₀ a₀ j+a) 0) :
    Straight W P p x l r₀ a₀ j u v a r ∨ Mark W P p x l β l 0 u v c := by
  obtain ⟨o,b,ho⟩ := unroll Z h hw Z₁ j
  have h₀ : |p.jump x l| ≤ x l := by linarith only [hg,abs_nonneg (p.jump x l)]
  have hc' := hc.nonneg Z hx h₀ hf hr he
  obtain ⟨hab,ha'⟩ := ho _ ha
  rw [ha'] at hc he
  have hu' := situated hg hu
  have h₁ := hc.read Z (Ferry.base Z hu') (Ferry.base Z hab)
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ (height p z) ⟨l,Finset.mem_univ l⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (r/height p z m)
  have hn' := (div_lt_iff₀ (Z.high m)).mp hn
  have h₂ := Fjord.trace Z hx h₀ hf (fun j ↦ hm j (Finset.mem_univ j))
    hu' (situated hg hv) huv ⟨le_rfl,Z.high _⟩ hr (by rwa [zero_add] : 0+r < n*height p z m)
    hab ⟨le_rfl,Z.high _⟩ he h₁ hc'
  refine h₂.imp_left ?_
  intro h₃ w hw' hh
  rw [h₃ _ hw',(ho _ hh).2,add_right_comm a b]

end Fjord
end Riding
end Defect
end PMix.Fixed
