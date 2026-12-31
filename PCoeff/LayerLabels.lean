module

public import PCoeff.LayerStamp

/-! # The ordered copies have the correct letters independently of their spacing -/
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

variable {v : Fin k → ℝ}

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}

variable {T : ℝ → ℝ} {P Q R : Fin (n+1) → ℝ}

variable {X Y : Fin k → ℝ}

variable {N : ℕ} {L : Fin (N+1) → ℝ} {D : Fin (n+1) → Fin k} {E : Fin (N+1) → Fin k}

variable {φ : Fin (N+1) ≃ Fin (n+1) × Fin m}

theorem copyLabels (hp : p.Valid) (hx : ∀ j, 0 < x j) (hf : Function.Injective f)
    {f' : Fin n → ℝ} (ho : Aligned f f') (ha : ∀ i, f' i ∈ piece p.top x (A' i)) (hb : ∀ i, g i ∈ piece p.top x (B' i))
    (hg : Aligned f g) (he : Same A' B') : A' = B' := by
  have h₁ : Aligned f (position p.top x ∘ A') :=
    fun i j hij ↦ arrange hp.1 hx (hp.2.2 _).1 (hp.2.2 _).1 (ha i) (ha j) (ho i j hij)
  have h₂ : Aligned f (position p.top x ∘ B') :=
    fun i j hij ↦ arrange hp.1 hx (hp.2.2 _).1 (hp.2.2 _).1 (hb i) (hb j) (hg i j hij)
  have hh (t) := he (fun o ↦ below t (position p.top x o))
  funext i
  have h₃ := le_antisymm (read hf h₂ h₁ (fun t ↦ (hh t).ge) i)
    (read hf h₁ h₂ (fun t ↦ (hh t).le) i)
  apply piece_unique hx (show position p.top x (A' i) ∈ piece p.top x (A' i)
    from ⟨le_rfl,lt_add_of_pos_right _ (hx _)⟩) _ (hp.2.2 _).1 (hp.2.2 _).1
  change position p.top x (A' i) = position p.top x (B' i) at h₃
  rw [h₃]
  exact ⟨le_rfl,lt_add_of_pos_right _ (hx _)⟩

end Rank

end Hinge

end Prism
end PMix.Fixed
