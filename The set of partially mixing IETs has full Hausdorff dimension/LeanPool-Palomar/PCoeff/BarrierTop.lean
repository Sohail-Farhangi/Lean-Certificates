module

public import PCoeff.BarrierConsent

/-! # A two-route formula on the entire top strip -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Barrier
open Prism.Shape
variable {l h : Fin k}


theorem shape (Z : Floor W p x z d P)
    (hI : End p i B C) (hs : 0 < spanLen C x) (hl : spanLen C x ≤ x i)
    (ha : R p x i ≤ a) (hy : y ∈ Ico 0 (L p z i))
    (hf : follows p x (n::V) a b) (hb : b ∈ piece p.top x j)
    (hr : route p z i j (n::V) y) : j = i ∧ n ∈ C ∧ V = [] := by
  rcases hr with ⟨ht,U,hU,he⟩
  have hi : i ∉ n::V := by
    apply excludes Z.high
    have hy' := (clear Z hy).2
    have hh := ht.1
    linarith only [hy',hh]
  have hj : j = i := by
    by_contra hn
    exact List.cons_ne_nil n V (outside hI Z.widths hl ha hn hf hb hi hU he)
  subst j
  rw [profile,sub_self,sub_zero] at he
  exact ⟨rfl,Arc.one hI Z.widths hs hl ha hf (he ▸ counts_nn U)⟩

theorem top_test (Z : Floor W p x z d P) (hd : 0 < d) (hz : 0 ≤ ∑ l, z l)
    (hx : Independent x) (hI : End p i B C) (hs : 0 < spanLen C x) (hl : spanLen C x ≤ x i)
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (L p z i)) :
    P (L p x i+u) y ∈ seek W (-spanLen C x) (height p z i) ↔ Top p x z i C u y := by
  rw [consent Z hd hz hx hs.le (hI.jump x) hu hy]
  constructor
  · rintro ⟨V,j,b,hf,hb,hr⟩
    cases V with
    | nil =>
      change R p x i+u = b at hf
      subst b
      exact ⟨j,hb,.inl hr⟩
    | cons n V =>
      obtain ⟨rfl,hn,rfl⟩ := shape Z hI hs hl (le_add_of_nonneg_right hu.1) hy hf hb hr
      exact ⟨n,hf.1,.inr ⟨hn,hr⟩⟩
  rintro ⟨j,hj,hr|⟨h,hr⟩⟩
  · exact ⟨[],j,_,rfl,hj,hr⟩
  exact ⟨[j],i,_,⟨hj,rfl⟩,hI.late Z.widths h hl (arrives Z.valid Z.widths hj),hr⟩

end Barrier

end Riding

end Defect

end PMix.Fixed
