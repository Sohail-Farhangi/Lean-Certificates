module

public import PCoeff.ChimeRolled
public import PCoeff.StraitSpan
public import PCoeff.StraitCertain

/-! # Evaluating both jump displacements on the restricted widths -/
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


namespace Strait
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


theorem Screen.second (hd : Screen p x l I G S) (Z : Floor W p x z d P)
    (h : Walk p J r₀) (hw : Widths J x a₀) (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P)
    (hx : Independent x) (hf : Facing β (L p x l) (R p x l))
    (hl : l ∉ itinerary J j) (hm : Mute x l (r₀.jump a₀ j))
    (hg : 4*|r₀.jump a₀ j| ≤ a₀ j) :
    ∃ a, Lifted x (sizes p x G) (r₀.jump a₀ j) a ∧ |a| = share G (strip r₀ a₀ j) := by
  obtain ⟨u,hu,v,hv,he,hh⟩ := turn_span Z₁.widths hg hd.cut.source
  subst v
  have hv' : u+(↑(1:ℤ):ℝ)*r₀.jump a₀ j ∈ Ico 0 (a₀ j) := by simpa using hv
  have h₀ := Ferry.arrive Z h hw Z₁ hm hu hv' β false
  rw [Int.cast_one,one_mul,one_mul] at h₀
  have h₁ := hd.certain Z h hw Z₁ hx hf hl hu hv (Z₁.high _).le h₀
  rw [add_sub_cancel_left] at h₁
  exact ⟨_,h₁,hh⟩

theorem Screen.first (hd : Screen p x l I G S) (Z : Floor W p x z d P)
    (hx : Independent x) (hf : Facing β (L p x l) (R p x l)) :
    ∃ a, Lifted x (sizes p x G) (p.jump x l) a ∧ share G (strip p x l) ≤ |a| + flux I G := by
  obtain ⟨u,hu,v,hv,he,hh⟩ := turn_span Z.widths hd.cut.broad hd.cut.source
  subst v
  have hv' : u+(↑(1:ℤ):ℝ)*p.jump x l ∈ Ico 0 (x l) := by simpa using hv
  have h₀ := Chime.Run.roll Z hu hv' rfl β
  rw [Int.cast_one,one_mul,one_mul] at h₀
  obtain ⟨a,ha,ha'⟩ := hd.trace Z hx hf hu hv (Z.high l).le h₀.1
    ⟨l,l,_,_,Ferry.base Z hu,Ferry.base Z hv,h₀.2⟩
  rw [show L p x l+(u+p.jump x l)-(L p x l+u) = p.jump x l by ring] at ha
  refine ⟨a,ha,?_⟩
  rw [← hh]
  have ht : 0+waiting p x l l u-waiting p x l l (u+p.jump x l) ≤ 1 := by
    linarith only [(waiting_range p x l l u).2,(waiting_range p x l l (u+p.jump x l)).1]
  have h₁ := ha'.trans (mul_le_of_le_one_left (flux_nn _ _) ht)
  linarith only [abs_sub_abs_le_abs_sub
    (lengthTo G (L p x l+(u+p.jump x l)) - lengthTo G (L p x l+u)) a,h₁]

end Strait
end Riding
end Defect
end PMix.Fixed
