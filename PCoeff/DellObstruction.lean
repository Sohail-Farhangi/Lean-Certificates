module

public import PCoeff.DellConflict
public import PCoeff.DellRespond
public import PCoeff.DellHit

/-! # The only possible switch to a large target has substantial flux -/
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


def PreparedAt (W : Axes μ) (P : ℝ → ℝ → X) (x : Fin k → ℝ) (s t : ℝ) (G : Set ℝ) (a : ℝ) :=
  Responsive W P x s t a ∧ 7*|s| ≤ 4*diameter G a s

theorem Sieve.prepared (h : Sieve p x l I G S) (Z : Floor W p x z d P) (hx : Independent x)
    (ha : PreparedAt W P x s t G a ∨ PreparedAt W P x s t G (p.iet x a))
    (hb : Responsive W P x s t b) (hB : 2*diameter G b s ≤ 3*|s|)
    (he : (p.iet x)^[n₀] a = b) (hne : a ≠ b) :
    |s| ≤ 16*(visits (p.iet x) (Dell.rim p x l) n₀ a*flux I G) := by
  rcases ha with ha|ha
  · exact h.bill Z hx ha.1 hb he ha.2 hB
  cases n₀ with
  | zero => exact (hne he).elim
  | succ n =>
    rw [Function.iterate_succ_apply] at he
    have hh := h.bill Z hx ha.1 hb he ha.2 hB
    rw [visits]
    exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (flux_nn _ _))
      (by norm_num))

theorem Sieve.obstruction (h : Sieve p x l I G S) (Z : Floor W p x z d P) (hx : Independent x)
    (Z₁ : Floor W r₀ a₀ z₀ d₀ P) (hw : Widths J x a₀) (hI : MeasurableSet I)
    (hG : G = Firth.keep (p.iet x) (ret p x) I D)
    (hD : Weir.Target W P r₀ a₀ j s t 1 D)
    (hd : Disjoint I D) (hh : ∃ a ∈ I, ∃ n : ℕ, (p.iet x)^[n] a ∈ D)
    (hm : 16*volume.real (Dell.rim p x l \ I) < |s|)
    (hp : ∀ a ∈ I, PreparedAt W P x s t G a ∨ PreparedAt W P x s t G (p.iet x a)) :
    False := by
  apply conflict h hI hm (by rw [hG]; exact lost_exists hh)
  intro a ha
  rw [hG,Firth.lost] at ha
  obtain ⟨ha,n,hn,ht⟩ := ha
  obtain ⟨v,hv,hv'⟩ := hD _ hn
  have h₀ := (respond Z₁ hv.1).bigger hw
  have h₁ := hv.2.2 G h.source (by rw [hG]; exact keep_miss)
  simp only [Nat.cast_one,one_mul] at h₁
  refine ⟨n,?_⟩
  rw [← before ht]
  exact h.prepared Z hx (hp _ ha) h₀ h₁ hv'
    (fun he ↦ disjoint_left.mp hd ha ((hv'.trans he.symm) ▸ hn))

end Dell
end Riding
end Defect
end PMix.Fixed
