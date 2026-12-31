module

public import PCoeff.GateFinal
public import PCoeff.BulkScale

/-! # Large products outside slightly enlarged gates -/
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

theorem enlarged_hit {v : ℝ} (hv : u ≤ v) (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hu : Gently T.toChanneled v)
    (hb : ∀ s t : ℝ, |s| *t < a → Peak.Channeled.Spot.bill T.toChanneled s t v < (1/2)*(Speed.length T.L)⁻¹) :
    observed (test T.row T.L T.R) u ≤ᵐ[pairedLaw T.row T.L T.R]
      visitors T.row T.L T.R v ∪ (burst T.toChanneled u a \ visitors T.row T.L T.R v) := by
  filter_upwards [law_separated T.cut T.standard,RankBand.law_independent T.cut]
  rintro ⟨y,z⟩ h₀ h₁ ⟨hz,H,x,hx,hy,hh⟩
  change widthMap H x = y at hy
  subst y
  obtain ⟨f,hf⟩ := mem_test.mp hh
  let s := T.row.jump (widthMap H x) ⬝ᵥ f
  let t := height T.row z ⬝ᵥ f
  rcases le_or_gt a (|s| *t) with h|h
  · by_cases hm : (widthMap H x,z) ∈ visitors T.row T.L T.R v
    · exact Or.inl hm
    exact Or.inr ⟨⟨hz,H,x,hx,rfl,f,hf,h⟩,hm⟩
  have hx' : Entrance T (widthMap H x) z :=
    ⟨(width_apply T.cut H hx).1,inlet_source hz,h₀,h₁⟩
  have he := (area_normal T.cut T.standard hx'.wide hx'.tall).1
  have hf' : Wins H v x z f :=
    ⟨hf.1,hf.2.1,(mul_le_mul_of_nonneg_right (sub_le_sub_left hv 1)
      ((fee_pos T.cut).le.trans he)).trans hf.2.2⟩
  rw [dotProduct_comm] at he
  have hc := (hb s t h).trans_le (mul_le_mul_of_nonneg_left he (by norm_num))
  have hp := (fee_pos T.cut).le.trans he
  obtain ⟨q,v,y,i,j,hv,hn,hv',hi,hq,hw,he,hl,hm,ha⟩ := run_hit (C:=T.toChanneled)
    hr hx hx'.tall hu hf' rfl rfl (hc.trans_le (mul_le_of_le_one_left hp (by norm_num)))
  exact Or.inl (receive T.cut hx hq hv hv' (hx'.enters hk ht hr hq hw hi hn he hu hl hm.2
    (ha.trans hc)))

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
