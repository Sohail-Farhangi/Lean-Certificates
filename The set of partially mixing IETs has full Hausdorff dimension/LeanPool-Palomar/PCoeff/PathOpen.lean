module

public import PCoeff.PathShift

/-! # First excursions as a condition on the endpoints alone -/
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


namespace PathCost
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}


def Open (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x z : Fin k → ℝ)
    (l : Fin k) (β : Bool) (u y t : ℝ) :=
  ∃ j v b, v ∈ Ico 0 (x j) ∧ b ∈ Ico 0 (height p z j) ∧
    W.V.move t (P (L p x l+u) y) = P (L p x j+v) b ∧ Count x l β l j (v-u) 0

theorem Open.shifted (ho : Open W P p x z l β u y t)
    (Z : Floor W p x z d P) (hd : 0 < d)
    (hx : Independent x) (hg : |p.jump x l| ≤ x l)
    (hf : Keel.Facing β (L p x l) (R p x l))
    (hu : u ∈ Ico 0 (x l)) (hy : y ∈ Ico 0 (height p z l))
    (ht : 0 ≤ t) (ha : Against β (v-u)) (hw : v ∈ Ico 0 (x l))
    (hq : color W P p x l y t u = color W P p x l y t v) :
    Jet.Clear W P p x l y t 0 v := by
  obtain ⟨j,w,b,hv,hb,he,hc⟩ := ho
  have hr := color_eq.mp hq
  have hs : |v-u| ≤ x l := by rw [abs_le]; constructor <;> linarith only [hu.1,hu.2,hw.1,hw.2]
  by_cases hj : j = l
  · subst j
    obtain ⟨c,_,h₁,h₂⟩ := PathCost.count Z hg hf hu hy hv hb ht he
    obtain ⟨n,hn⟩ := (h₂ (Count.unique hx h₁ hc) rfl).2
    have hm : w+(v-u) ∈ Ico 0 (x l) := by
      unfold Rows.jump at hn
      unfold Keel.Facing L R at hf
      cases β
      · have hf' : position p.bottom x l ≤ position p.top x l := hf
        have ha' : 0 ≤ v-u := ha
        exact ⟨add_nonneg hv.1 ha',by linarith only [hw.2,hn,
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) (sub_nonpos.mpr hf')]⟩
      have hf' : position p.top x l ≤ position p.bottom x l := hf
      have ha' : v-u ≤ 0 := ha
      exact ⟨by linarith only [hw.1,hn,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr hf')],
        (add_le_of_nonpos_right ha').trans_lt hv.2⟩
    rw [he,Z.along l _ _ _ hv hm (by rw [← height_roof]; exact hb)] at hr
    exact free Z hx hg hf hw hy hm hb hr.symm
      (by rw [show w+(v-u)-v = w-u by ring]; exact hc)
  have hw' : u+(v-u) ∈ Ico 0 (x l) := by rwa [add_sub_cancel]
  simpa only [add_sub_cancel] using PathCost.shift Z hd hx hg hf hu hy hj hv hb ht he hc hs ha hw'
    (by rw [add_sub_cancel,hr])

end PathCost
end Riding
end Defect
end PMix.Fixed
