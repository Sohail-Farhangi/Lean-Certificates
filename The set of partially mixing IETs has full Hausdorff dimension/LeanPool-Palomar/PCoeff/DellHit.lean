module

public import PCoeff.DellStep

/-! # Reaching a later half-column from an almost full suffix -/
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


theorem read (hp : p.Valid) (hx : ∀ i, 0 < x i) (hl : Terminal p.top l)
    (hG : MeasurableSet G) (hc : Carried p x G G) :
    |p.jump (sizes p x G) l| = share G (Dell.rim p x l) := by
  have h₀ : L p x l+x l = ∑ i, x i := hl.total hp.1 (fun i ↦ (hp.2.2 i).1) x
  have hh := piece_subset_base hp.2.1 (fun m ↦ (hp.2.2 m).2) hx l
  have ht : R p x l + x l ≤ ∑ i, x i := by
    by_contra! hn
    have hs : ∑ i, x i ∈ piece p.bottom x l :=
      ⟨(hh (show R p x l ∈ piece p.bottom x l from
        ⟨le_rfl,lt_add_of_pos_right _ (hx l)⟩)).2.le,hn⟩
    exact (hh hs).2.false
  have ha := Firth.interval hG (add_nonneg (position_nonneg _ _ hx) (hx l).le) ht
  have hb := hc.shift hp hx hG hG (show x l ∈ Icc 0 (x l) from ⟨(hx _).le,le_rfl⟩)
  rw [h₀] at hb
  rw [Dell.rim]
  have he : p.jump (sizes p x G) l = -share G (Ico (R p x l+x l) (∑ i, x i)) := by
    linarith only [ha,hb]
  rw [he,abs_neg,abs_of_nonneg (show 0 ≤ share G _ from measureReal_nonneg)]

theorem not_seen (hp : p.Valid) (hx : ∀ i, 0 < x i) (hg : Terminal p.top l)
    (hD : MeasurableSet D) (ha : ∀ a ∈ I, ∀ n : ℕ, (p.iet x)^[n] a ∉ D) :
    |p.jump (sizes p x (returning (p.iet x) D)) l| ≤ volume.real (Dell.rim p x l \ I) := by
  rw [Dell.read hp hx hg (returning_meas (Order.measurable_iet p x) hD) (carries hp hx D)]
  exact measureReal_mono (fun _ h ↦ ⟨h.2,disjoint_left.mp (avoided ha) h.1⟩)
    (measure_ne_top_of_subset sdiff_subset measure_Ico_lt_top.ne)

theorem hit (hd : continued r₀ a₀ b)
    (h : Walk p J r₀) (hp : p.Valid) (hw : Widths J x a₀)
    (hf : facing p l U) (hg : Terminal p.top l)
    (hi : 2*b*b*volume.real (Dell.rim p x l \ I) < |p.jump x l|)
    (hD : MeasurableSet D) (h₁ : D ⊆ piece r₀.top a₀ j)
    (h₂ : a₀ j ≤ 2*volume.real D) :
    ∃ a ∈ I, ∃ n : ℕ, (p.iet x)^[n] a ∈ D := by
  by_contra! h₀
  have hr := h.valid hp
  have hy := (h.width_iff.mp hw).1
  have ha := piece_subset_base hr.1 (fun i ↦ (hr.2.2 i).1) hy j
  have hs : PMix.Rauzy.base a₀ ⊆ PMix.Rauzy.base x := Ico_subset_Ico_right
    (Finset.sum_le_sum (fun i _ ↦ Edge.width_mono hw i))
  let G := returning (p.iet x) D
  have hv : volume.real D ≤ sizes r₀ a₀ G j := by
    rw [← full_return hp hw.positive hD (h₁.trans (ha.trans hs))]
    exact measureReal_mono (inter_subset_inter Subset.rfl h₁)
      (measure_ne_top_of_subset inter_subset_right measure_Ico_lt_top.ne)
  have hb := hd.lower h hp hw (returning_meas (Order.measurable_iet p x) hD)
    (carries hp hw.positive D) (h₂.trans (mul_le_mul_of_nonneg_left hv (by norm_num))) hf
  exact hi.not_ge (hb.trans (mul_le_mul_of_nonneg_left (Dell.not_seen hp hw.positive hg hD h₀)
    (by nlinarith only [sq_nonneg b])))

end Dell
end Riding
end Defect
end PMix.Fixed
