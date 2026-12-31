module

public import PCoeff.MoorShort
public import PCoeff.MoorRate

/-! # Fitting two terminal columns and the exterior cost conditions -/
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


theorem Facing.tight (h : Facing q y v i j d R u)
    (hq : q.Valid) (hy : ∀ m, 0 < y m) (hz : ∀ m, 0 < height q v m) (hc : v ∈ cone q)
    (hd : 0 < d) (hu : 0 < u) (hb : (Speed.length T.L)⁻¹ ≤ height q v ⬝ᵥ y)
    (hA : height q v ⬝ᵥ y ≤ 1)
    (hw : |spanLen W v| * d ≤ max (roller k R) (wallRate T)*u) :
    Tight q i j W (envelope T (roller k R)) u y v := by
  have : NeZero k := T.cut.ne
  have h₀ := roller_two k R
  have h₁ : roller k R ≤ envelope T (roller k R) := le_max_left ..
  have h₂ := (roller_self k R).trans h₁
  have hp := zero_le_two.trans (h₀.trans h₁)
  have he := extremes hq hc h.top h.bottom h.different
  refine ⟨one_le_two.trans (h₀.trans h₁),h.different,hy,hz,hc,(inv_pos.mpr
    (Speed.length_pos T.L)).trans_le hb,h.cap₂.trans (mul_le_mul h₂ h.left hd.le hp),
    ?_,?_,fun _ hm ↦ interior_bound hq hc h.top h.bottom hm,
    h.enlarged hy hc hd hb hA he.1,h.enlarged hy hc hd hb hA he.2.1,
    h.enlarged hy hc hd hb hA he.2.2,?_⟩
  · intro m hm
    exact lift_cost hu.le (mul_nonneg (hz m).le (hy m).le) (h.cost m hm) hb
  · intro m hm hn
    exact (h.skirt m hm hn).trans (mul_le_mul (mul_le_mul_of_nonneg_right h₂ hu.le)
      h.left hd.le (mul_nonneg hp hu.le))
  exact envelope_charge (T:=T) (zero_le_two.trans h₀) (abs_nonneg _)
    (h.cap₁.trans (mul_le_mul_of_nonneg_right (roller_self k R) hd.le)) hu.le hw hb

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
