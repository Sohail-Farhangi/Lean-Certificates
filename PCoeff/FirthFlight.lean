module

public import PCoeff.FirthTrace

/-! # Weighted displacement from one base to another -/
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


namespace Firth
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


theorem Cut.base_flight (hd : Cut p x l G S) (Z : Floor W p x z d P) (hx : Independent x)
    (hf : Facing β (L p x l) (R p x l))
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j)) (ht : 0 ≤ t)
    (he : W.V.move t (P (L p x i+u) 0) = P (L p x j+v) 0)
    (hc : Ledger P p x z l β (P (L p x i+u) 0) (P (L p x j+v) 0) c) :
    ∃ U, p.jump x ⬝ᵥ vector U = L p x j+v-(L p x i+u) ∧
      |lengthTo G (L p x j+v)-lengthTo G (L p x i+u)-p.jump (sizes p x G) ⬝ᵥ vector U| ≤
        (c+1)*loss p x l G := by
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ (height p z) ⟨l,Finset.mem_univ l⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (t/height p z m)
  have hn' := (div_lt_iff₀ (Z.high m)).mp hn
  have hg : |p.jump x l| ≤ x l := by linarith only [hd.broad,abs_nonneg (p.jump x l)]
  obtain ⟨U,hU,h₀⟩ := hd.trace (I:=strip p x l) measure_Ico_lt_top.ne hd.equal Z hx hg hf (fun j ↦ hm j (Finset.mem_univ j))
    hu ⟨le_rfl,Z.high _⟩ ht (by rwa [zero_add] : 0+t < n*height p z m)
    hv ⟨le_rfl,Z.high _⟩ he (hc.read Z (Ferry.base Z hu) (Ferry.base Z hv))
  refine ⟨U,hU,h₀.trans (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ loss p x l G from measureReal_nonneg))⟩
  linarith only [(waiting_range p x l i u).2,(waiting_range p x l j v).1]

end Firth
end Riding
end Defect
end PMix.Fixed
