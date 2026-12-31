module

public import PCoeff.JetTrack

/-! # Agreement propagates across one roof and yields a tracked hit -/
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


namespace Jet
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}


theorem extend (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i))
    (hv : v ∈ Ico 0 (x i)) (hy : 0 ≤ y)
    (he : R p x i+u = L p x j+a) (hf : R p x i+v = L p x j+b)
    (ht : Track W P p x j 0 a b t) : Track W P p x i y u v (height p z i-y+t) := by
  intro r hr
  rcases lt_or_ge r (height p z i-y) with h|h
  · exact first Z hu hv hy _ ⟨hr.1,h⟩
  have hh := ht (r-(height p z i-y)) ⟨sub_nonneg.mpr h,by linarith only [hr.2]⟩
  rw [← Wake.next Z hu he y,← Wake.next Z hv hf y,← W.V.add,← W.V.add,
    add_sub_cancel,show b-a = v-u by linarith only [he,hf]] at hh
  exact hh

theorem traced (Z : Floor W p x z d P) (hK : ∀ j, M ≤ height p z j)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x i)) (huv : u ≤ v)
    (hy : y ∈ Ico 0 (height p z i)) (ht : 0 ≤ t) (hn : y+t < N*M) :
    W.H.move (v-u) (W.V.move t (P (L p x i+u) y)) = W.V.move t (P (L p x i+v) y) ∨
      Hit W P p x i y t u v := by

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
      rcases ih ha' hb' (by linarith only [huv,he,hf]) hz hb hn' with hr|⟨c,hc,r,hr,l,hl,htr⟩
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
      refine ⟨_,hc',height p z i-y+r,⟨add_pos_of_nonneg_of_pos ha hr.1,by linarith only [hr.2]⟩,
        l,?_,extend Z hu' hv hy.1 he' hf htr⟩
      rwa [W.V.add,Wake.next Z hu' he' y]
    exact .inr ⟨c,hc,_,⟨sub_pos.mpr hy.2,by linarith only [h]⟩,l,hl,
      first Z ⟨hu.1.trans hc.1.le,hc.2.trans_lt hv.2⟩ hv hy.1⟩

end Jet
end Riding
end Defect
end PMix.Fixed
