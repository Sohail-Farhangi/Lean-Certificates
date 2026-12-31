module

public import PCoeff.PoplarLadder
public import PCoeff.PoplarSelect

/-! # A finite choice of controlled cuts with arbitrarily broad terminals -/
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
namespace Poplar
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


def Located (T : Shining π) (δ Q : ℝ) (F : Fin (k+1) → ℝ × ℝ)
    (L : ℝ → ℝ → ℝ) (u : ℝ) (X z : Space k) :=
  ∀ {H : Block T.row T.L T.R 1} {x f : Space k}, X = widthMap H x →
    x ∈ slice T.R → z ∈ inlet T.row T.L → Wins H u x z f → Pin H x z f δ →
    ∀ {d}, d = |T.row.jump X ⬝ᵥ f| → δ ≤ d*(height T.row z ⬝ᵥ f) →
      ∃ n, GateAt Q (F n).1 (F n).2 (L (F n).1 (F n).2) u d T.row (spell H) X z

theorem locate (hg : Gauge T a K) (hδ : 0 < δ) (hQ : wallRate T ≤ Q)
    (L : ℝ → ℝ → ℝ) :
    ∃ F : Fin (k+1) → ℝ × ℝ, (∀ n, 2 ≤ (F n).1 ∧ 2/δ ≤ (F n).1 ∧ 0 ≤ (F n).2) ∧
      ∀ᶠ r in usual T, Located T δ Q F L r.1 r.2.1 r.2.2 := by
  obtain ⟨b,hb⟩ := Riding.Ria.uniform_exists T.cut.rp
  obtain ⟨s,hs,hh⟩ := ladder T hQ b (2/δ) L
  refine ⟨fun i ↦ ((s i).B,(s i).E),fun n ↦ ⟨(s n).hp.width,hs n,?_⟩,?_⟩
  · have ht := zero_le_two.trans (wallRate_large T).le
    have h₀ := ht.trans hQ
    have h₁ := ht.trans (s n).hp.height
    have h₂ := zero_le_two.trans (s n).hp.width
    exact le_trans (by unfold Bank.costFactor; positivity) (s n).hp.cost
  have h := simultaneously hg hδ _ (fun n ↦ (s n).hp.width) hs hQ
  have hi : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu' : Tendsto (fun u : ℝ ↦ wallRate T*u) (𝓝[>] 0) (𝓝 0) := by
    simpa using hi.const_mul (wallRate T)
  filter_upwards [entrants T,h,Swell.first unit_small T,
    Swell.first (hu'.eventually (gt_mem_nhds T.small)) T]
  rintro ⟨u,X,z⟩ he hC hu hw H x f rfl hx hz hf hp d hs' ht
  have he' := he hz (width_apply T.cut H hx).1
  obtain ⟨n,m,hm,i,hF⟩ := hC rfl hx hz hf hp hs' ht
  have h₀ := rate_bound he' hu.1.le hf.2 rfl
  rw [← hs'] at h₀
  have hd : 0 < d := lt_of_le_of_ne (by rw [hs']; exact abs_nonneg _) (by
    rintro rfl; rw [zero_mul] at ht; exact hδ.not_ge ht)
  have hd' := (le_add_of_nonneg_right (show 0 ≤ volumeLoss T.row (widthMap H x) f
    (T.row.jump (widthMap H x) ⬝ᵥ f) from measureReal_nonneg)).trans h₀
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hh n m hm)
  obtain ⟨hB,hL⟩ := max_le_iff.mp h₁
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  obtain ⟨q,M,y,j,o,hM,hq,hy,hg₀,hl,hj,hn,hb₀,hh'⟩ :=
    (s n).hp.select he' hg.solitary hx hf hu.1.le hs' (hd'.trans hw.le) hb hd hd'
      hB h₃ h₄ hF
  exact ⟨n,q,M,y,j,o,hM,hq,hy,hg₀,hl,hj,hn,
    (mul_le_mul_of_nonneg_right hL hd.le).trans_lt hb₀,hh'⟩

end Poplar

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
