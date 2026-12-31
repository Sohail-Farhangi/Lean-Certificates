module

public import PCoeff.BowerStage
public import PCoeff.TroveFirst
public import PCoeff.BowerChoose

/-! # A uniform alternative for every pinned comparison -/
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

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Bower
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper

open Gulf
variable {F₁ F₂ : ℝ → Set (Joint k)} {P₁ P₂ : Set (ℝ × Joint k)} {C₁ : ℝ}

open Swell
variable {F₁' : ℝ} {m₁ n₁ : ℕ}

open Riding.Spray
variable {d₁ : ℝ}

open Gate.Deck
variable {d₂ A₁ G₁ T₁ H₁ : ℝ}

open Spark
variable {u₁ u₂ : ℝ} {v₁ v₂ : Space k}

open Ember Glow
variable {κ : ℝ}

open Flare
variable {B' F' : ℝ}

open Riding.Ports
variable {ε : ℝ}

open Cairn Traverse.Bank.Trove
variable {b₂ b₃ : ℝ}

variable {B₀ Q₀ U₀ A₂ E₂ : ℝ}


def Fork (T : Shining π) (X z : Space k) (d u a B Q U A : ℝ) (N : ℕ)
    (l : List (Arrow (Fin k))) :=
  Breach (B*d) (Q*u/d) T.row l X z ∨
    (Guard (B*d) (Q*u/d) T.row l X z ∧ ∃ i j, i ≠ j ∧
      Sweep T X z d a u N l (B*d) (Q*u/d) A i ∧
      Sweep T X z d a u N l (B*d) (Q*u/d) (U*u) j)

def ChoiceAt (T : Shining π) (a δ B Q U A u : ℝ) (N : ℕ) (X z : Space k) :=
  ∀ {H : Block T.row T.L T.R 1} {x f : Space k}, X = widthMap H x →
    x ∈ slice T.R → z ∈ inlet T.row T.L → Wins H u x z f → Pin H x z f δ →
    ∀ {d}, d = |T.row.jump X ⬝ᵥ f| → δ ≤ d*(height T.row z ⬝ᵥ f) →
    ∃ M, M <+: spell H ∧ Fork T X z d u a B Q U A N M

theorem choose (hg : Gauge T a K) (hδ : 0 < δ) (hB : 2/δ ≤ B₀)
    (hT : Terms T B₀ Q₀ U₀ A₂ E₂ R N₀) (hN : k*16 < N₀)
    (hN' : Bell.reach T δ ≤ 16*need N₀) :
    ∀ᶠ r in usual T, ChoiceAt T a δ B₀ Q₀ U₀ A₂ r.1 N₀ r.2.1 r.2.2 := by
  filter_upwards [entrants T,Swell.first (hT.stage hg.pos) T,
    Bell.wall hg hδ hT.fee (by decide) hN hN']
  rintro ⟨u,X,z⟩ he hS hh H x f rfl hx hz hf hp d hs ht
  have he' := he hz (width_apply T.cut H hx).1
  have hd : 0 < d := pos_of_mul_pos_left (hδ.trans_le ht)
    (by
      by_contra! h
      exact hδ.not_ge (ht.trans (mul_nonpos_of_nonneg_of_nonpos (by rw [hs]; exact abs_nonneg _) h.le)))
  have h₀ := rate_bound he' hS.1.le hf.2 rfl
  rw [← hs,volumeLoss,← missed_eq T.standard.1 (slice_normal T.cut he'.wide).1 rfl] at h₀
  have h₁ := hT.bounds hS hd ((le_add_of_nonneg_right measureReal_nonneg).trans h₀)
  have hpin := hp
  obtain ⟨q,M,N,y,hl,_,h,_,hw,_,_,hn,_,_⟩ := hp
  refine ⟨M,⟨N,hl⟩,?_⟩
  have h₂ := source_base T.cut T.standard he'.tall
  have h₃ : Bank.Safe (B₀*d) (Q₀*u/d) (widthMap H x) (height T.row z) :=
    ⟨he'.pos,fun i _ ↦ ((height_le h₂.1 i).trans_eq h₂.2).trans h₁.time⟩
  rcases Bank.Trove.first h T.standard.1 hw h₃ with hG|hG
  · refine Or.inr ⟨hG,hT.two hS hh hx hz he' hf hs hpin ht h₁ h hw hG ?_⟩
    intro i
    have h₄ : 2*(|T.row.jump (widthMap H x) ⬝ᵥ f|/δ) ≤ B₀*d := by
      rw [← hs,show 2*(d/δ) = 2/δ*d by ring]
      exact mul_le_mul_of_nonneg_right hB hd.le
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h₄ _) (he'.ahead h i).le).trans
      ((hn i).trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hd.le).trans h₀) zero_le_two))
  exact Or.inl hG

end Bower

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
