module

public import PCoeff.PineDanger
public import PCoeff.RowanGuard

/-! # The two forms of a competitor to the final column -/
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
namespace Pine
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

open Riding.Glen
variable {r₁ : Rows (Fin k)}

open Riding.Alto

open Birch

open Beech Riding.Ria

open Poplar Riding.Dike

open Elm Ash
variable {wn : ℕ → ℝ}

open Yew Rowan
variable {L₀ L₁ L₂ : ℝ}


def breach (T : Shining π) (M : List (Arrow (Fin k))) (q : Rows (Fin k))
    (y z : Space k) (i : Fin k) (d R B D u : ℝ) :=
  ∃ j l Y m, Walk q l q ∧ Widths l y Y ∧ (∀ n, n ≠ i → Y n = y n) ∧
    Duo q Y (undo (M++l) z) i j d R ∧ Y j < B*d ∧
    Y m < d ∧ D*u < Y m*height q (undo (M++l) z) m ∧
    height q (undo (M++l) z) j*Y m ≤ 2*(wallRate T*u)

def limitAt (T : Shining π) (δ a b Q L D u : ℝ) (X z : Space k) :=
  ∀ {H : Block T.row T.L T.R 1} {x f : Space k}, X = widthMap H x →
    z ∈ inlet T.row T.L → Pin H x z f δ →
    ∀ {d}, δ ≤ d*(height T.row z ⬝ᵥ f) →
    ∀ {q M y i}, Pivot T H x z f d (Q*u)⁻¹ u (Rowan.steps (bar T δ a b L)) q M y i →
      danger T q y (undo M z) i d (capW T δ a b L) D u ∨
      breach T M q y z i d (Q*u)⁻¹ (capW T δ a b L) D u

theorem choices (hg : Gauge T a K) (hδ : 0 < δ)
    (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hQ : 16*wallRate T < Q) (hQ' : Riding.Fennel.rate b < Q)
    (h₀ : 32 ≤ D) (h₁ : 16*Q ≤ D)
    (hD : capW T δ a b L*(2*wallRate T) ≤ D) :
    ∀ᶠ r in usual T, limitAt T δ a b Q L D r.1 r.2.1 r.2.2 := by
  let R' := max 1 (k*(2*D)/(Speed.length T.L)⁻¹)
  have hR : 1 ≤ R' := le_max_left ..
  have hR' : k*(2*D) ≤ (Speed.length T.L)⁻¹ * R' :=
    (div_le_iff₀' (fee_pos T.cut)).mp (le_max_right ..)
  have hQ₀ : 0 < Q := by linarith only [wallRate_large T,hQ]
  have hi : Tendsto (fun u : ℝ ↦ wallRate T*u) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hh.const_mul (wallRate T)
  have h₂ := (le_mul_of_one_le_left
    (mul_nonneg zero_le_two (zero_le_two.trans (wallRate_large T).le)) (large T δ a b L)).trans hD
  filter_upwards [many hg hδ b L hR,Elm.leaks hg hb hQ₀ hQ' h₀ h₁ (capW T δ a b L),
    Swell.first unit_small T,Swell.first (hi.eventually (gt_mem_nhds T.small)) T]
  rintro ⟨u,X,z⟩ hh hl hu h₃ H x f rfl hz hp d ht q M y i P₀
  have hc := P₀.survey
  have h₄ : 16*(Q*u)⁻¹*(wallRate T*u) < 1 := by
    rw [mul_comm 16,mul_assoc,inv_mul_lt_iff₀ (mul_pos hQ₀ hu.1),mul_one,← mul_assoc]
    exact mul_lt_mul_of_pos_right hQ hu.1
  rcases branch P₀ h₄ with hg'|⟨j,l,Y,h,hw,hy,hj,h₅⟩
  · have hd : d ≤ T.eps := by
      rw [hc.shift]
      have hr := rate_bound hc.entrance hc.rate hc.win.2 rfl
      exact ((le_add_of_nonneg_right (show 0 ≤ volumeLoss T.row (widthMap H x) f
        (T.row.jump (widthMap H x) ⬝ᵥ f) from measureReal_nonneg)).trans hr).trans h₃.le
    exact .inl (narrow P₀ hg.pos hd hz hp ht hb hh hD hR' (zero_le_one.trans hR) hg').2
  have h₆ := P₀.path.append h
  have h₇ := Cliff.widen P₀.path P₀.widths h hw
  have h₈ := hl rfl hz hc h₆ h₇ hj h₅.le
  unfold Dust at h₈
  push Not at h₈
  obtain ⟨m,hm,ha⟩ := h₈
  have h₉ : 2*(wallRate T*u) ≤ D*u := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ hc.rate
  exact .inr ⟨j,l,Y,m,h,hw,hy,hj,h₅,hm,ha,extra hj hc h₆ h₇ hm (h₉.trans_lt ha)⟩

end Pine

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
