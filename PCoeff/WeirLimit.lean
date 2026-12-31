module

public import PCoeff.WeirBeam
public import PCoeff.WeirCollision

/-! # There are few possible flights with the same displacement modulo the first jump -/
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


def possibleAt (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x z : Fin k → ℝ)
    (l : Fin k) (β : Bool) (r₀ : Rows (Fin k)) (a₀ : Fin k → ℝ) (j : Fin k) (e δ u : ℝ) :=
  u ∈ lane p x l ∧ ∃ a, room (a₀ j) |p.jump x l| a ∧ a-u = δ ∧
    (∃ m : ℤ, δ-e = m*p.jump x l) ∧ ∃ r, 0 ≤ r ∧ BeamAt W P p x z l β r₀ a₀ j u a r 0

theorem limit
    (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P)
    (hg : 4*|p.jump x l| ≤ x l) (hx : Independent x) (hy : Independent a₀)
    (hf : Facing β (L p x l) (R p x l))
    (hg₁ : 0 < |p.jump x l|) (hg₂ : 0 < |r₀.jump a₀ j|)
    (hfree : Bower.FreePair |p.jump x l| |r₀.jump a₀ j|)
    (hm : Mute a₀ j (p.jump x l)) (e : ℝ) :
    limited {δ | ∃ u, possibleAt W P p x z l β r₀ a₀ j e δ u} (k*(0+2)+2) := by
  have hh : Fintype.card (Option (Fin k × Fin (0+2)))+1 = k*(0+2)+2 := by
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rw [← hh]
  refine separation (fun i : Option (Fin k × Fin (0+2)) ↦
    From W P p x z l β (tag P p x r₀ a₀ j i) (fee 0 i))
    (fun _ _ _ hu hv ↦ hu.unique Z hx hg hf hv)
    (possibleAt W P p x z l β r₀ a₀ j e) (fun _ hd ↦ hd) ?_
  intro d₁ d₂ u v hu hv he huv
  obtain ⟨hu,a,ha,rfl,⟨m,hm'⟩,r,hr,hc⟩ := hu
  obtain ⟨hv,b,hb,rfl,⟨n,hn'⟩,t,_,hc'⟩ := hv
  rcases straighten Z h hw Z₁ hx hg hf hu hv huv (ha.mem hg₁.le) hr hc.2 hc.1 with hs|hp
  · have h₀ : a+(v-u) ∈ Ico 0 (a₀ j) := by
      constructor <;> linarith only [ha.1,ha.2,hu.1,hv.2,huv,hg₁]
    have h₁ : b-(a+(v-u)) = (↑(n-m):ℝ)*p.jump x l := by
      rw [Int.cast_sub,sub_mul]
      linarith only [hm',hn']
    have h₂ := collision Z₁ hy hfree hg₁ hg₂ hm h₀ (hb.mem hg₁.le) h₁
      (hs _ ⟨huv,le_rfl⟩ h₀) hc'.1
    exact (he (by linarith only [h₂])).elim
  exact Fjord.marked Z hg hu hv (N:=0) (by simp) hp

end Weir
end Riding
end Defect
end PMix.Fixed
