module

public import PCoeff.WakeFork

/-! # Propagation of horizontal translation or a first endpoint hit -/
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


namespace Wake
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]


def Mark (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (i : Fin k) (y t u v : ℝ) :=
  ∃ a ∈ Ioc u v, ∃ r ∈ Icc (0:ℝ) t, ∃ l,
    W.V.move r (P (L p x i+a) y) = P (L p x l) 0

theorem trace (Z : Floor W p x z d P) (hK : ∀ j, M ≤ height p z j)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x i)) (huv : u ≤ v)
    (hy : y ∈ Ico 0 (height p z i)) (ht : 0 ≤ t) (hn : y+t < N*M) :
    W.H.move (v-u) (W.V.move t (P (L p x i+u) y)) = W.V.move t (P (L p x i+v) y) ∨
      Mark W P p x i y t u v := by

  induction N generalizing t i y u v with
  | zero => simp at hn; exact (hn.not_ge (add_nonneg hy.1 ht)).elim
  | succ N ih =>
    rcases lt_or_ge (y+t) (height p z i) with h|h
    · left
      rw [Z.up,Z.up]
      have hy' : y+t ∈ Ico 0 (roof p z i) :=
        ⟨add_nonneg hy.1 ht,by rwa [height_roof] at h⟩
      simpa only [add_sub_cancel] using Z.along i u (v-u) (y+t) hu
        (by rwa [add_sub_cancel]) hy'
    have ha := sub_nonneg.mpr hy.2.le
    have hb := sub_nonneg.mpr h
    rcases fork Z hu hv huv y with ⟨j,a,b,ha',hb',he,hf⟩|⟨c,hc,l,hl⟩
    · have hz : (0:ℝ) ∈ Ico 0 (height p z j) := ⟨le_rfl,Z.high _⟩
      have hn' : 0+(y+t-height p z i) < N*M := by
        push_cast at hn
        linarith only [hn,hK i]
      rcases ih ha' hb' (by linarith only [huv,he,hf]) hz hb hn' with hr|⟨c,hc,r,hr,l,hl⟩
      · left
        rw [← Wake.next Z hu he y,← Wake.next Z hv hf y,← W.V.add,← W.V.add,
          show height p z i-y+(y+t-height p z i) = t by ring,
          show b-a = v-u by linarith only [he,hf]] at hr
        exact hr
      have he' : R p x i+(u+(c-a)) = L p x j+c := by linarith only [he]
      have hc' : u+(c-a) ∈ Ioc u v :=
        ⟨by linarith only [hc.1],by linarith only [he,hf,hc.2]⟩
      have hu' : u+(c-a) ∈ Ico 0 (x i) := ⟨hu.1.trans hc'.1.le,hc'.2.trans_lt hv.2⟩
      right
      refine ⟨_,hc',height p z i-y+r,⟨add_nonneg ha hr.1,by linarith only [hr.2]⟩,l,?_⟩
      rwa [W.V.add,Wake.next Z hu' he' y]
    exact .inr ⟨c,hc,_,⟨ha,by linarith only [h]⟩,l,hl⟩

end Wake
end Riding
end Defect
end PMix.Fixed
