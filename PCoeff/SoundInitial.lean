module

public import PCoeff.SoundPair
public import PCoeff.AltoInitial

/-! # The obstruction in the initial suspension -/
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


namespace Sound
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

theorem initial (hR : Room m x z d g) (ha : 0 < height p z ⬝ᵥ x)
    (hs' : |p.jump x ⬝ᵥ f| ≤ d) (hv : Above p x z f (1-u))
    (h : Walk p J r₀) (hw : Widths J x a₀)
    (h' : Walk r₀ M₃ r₁) (hw' : Widths M₃ a₀ b₀) (hi' : l ∉ itinerary M₃ i)
    (h₁ : Ready r₀ a₀ (undo J z) (undo J f) (p.jump x ⬝ᵥ f) u (height p z ⬝ᵥ x) l)
    (h₂ : Ready r₁ b₀ (undo (J++M₃) z) (undo (J++M₃) f) (p.jump x ⬝ᵥ f) u (height p z ⬝ᵥ x) i)
    (hf : ∃ U, Traverse.Bank.facing r₀ l U) (hk' : k < N)
    (hF : Bower.FreePair |r₀.jump a₀ l| |r₁.jump b₀ i|)
    (hg : |r₀.jump a₀ l| ≤ N*|p.jump x ⬝ᵥ f|) (hg' : |r₁.jump b₀ i| ≤ N*|p.jump x ⬝ᵥ f|)
    (hb : 16*need N*|p.jump x ⬝ᵥ f| ≤ a₀ l) (hb' : 16*need N*|p.jump x ⬝ᵥ f| ≤ b₀ i)
    (ht : 0 < height p z ⬝ᵥ f) (hu : u ≤ 1/40)
    (ha₁ : 7680*(height p z ⬝ᵥ x)*reach k N*u ≤ a₀ l*height r₀ (undo J z) l)
    (ha₂ : 7680*(height p z ⬝ᵥ x)*reach k N*u ≤ b₀ i*height r₁ (undo (J++M₃) z) i) :
    False := by
  let B := Fabric.make hR
  have := B.std
  have hE := Defect.realize hR B.calibrated ha B.unit hs' hv.2
  have Z' : Floor B.axes p x (product ℝ J *ᵥ undo J z) d B.put := by
    rw [cancel h]; exact B.floor
  have hc' : Calibrated Z' B.mput (height p z ⬝ᵥ x) := by
    revert Z'
    rw [cancel h]
    intro Z'
    exact B.calibrated
  obtain ⟨c,hc₀,Z₀,hc₁⟩ := Barrier.shrink Z' hc' h hw hR.pos l
  rw [undo_append h h' z,undo_append h h' f] at h₂
  rw [undo_append h h' z] at ha₂
  have he := transport_jump h B.floor.valid a₀ (undo J f)
  rw [← (h.width_iff.mp hw).2,cancel h] at he
  exact Sound.pair Z₀ hc₀ hc₁ ha h' hw' hi' h₁ h₂ hf hk' hF hg hg' hb hb'
    he.symm ht hE hu ha₁ ha₂

end Sound
end Riding
end Defect
end PMix.Fixed
