module

public import PCoeff.PathCrossing
public import PCoeff.KeelHorizontal

/-! # Horizontal escape from the right side of an overlapping column -/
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


theorem outgoing (Z : Floor W p x z d P) (hd : 0 < d)
    (hu : u ∈ Ico 0 (x l)) (hv : v ∈ Ico 0 (x j))
    (hy : y ∈ Ico 0 (height p z l)) (hb : b ∈ Ico 0 (height p z j))
    (he : W.H.move s (P (L p x l+u) y) = P (L p x j+v) b)
    (hj : j ≠ l) (hs : s ∈ Icc 0 (x l)) : Mute x l (u+s-v-x l) := by
  have hr : Here p z l (y-L p z l) := by rw [Here,add_sub_cancel,← height_roof]; exact hy
  have ht : Here p z j (b-L p z j) := by rw [Here,add_sub_cancel,← height_roof]; exact hb
  have hh : W.H.move s (cell P p x z l u (y-L p z l)) =
      cell P p x z j v (b-L p z j) := by simpa only [cell,add_sub_cancel] using he
  have hl : x l ≤ u+s := by
    by_contra! hn
    have hw : u+s ∈ Ico 0 (x l) := ⟨add_nonneg hu.1 hs.1,hn⟩
    have he' : cell P p x z l (u+s) (y-L p z l) = cell P p x z j v (b-L p z j) := by
      unfold cell at hh ⊢
      rw [← hh,Z.along l _ _ _ hu hw hr]
    exact hj (Riding.unique Z hw hv hr ht he').1.symm
  obtain ⟨o,ho,hq⟩ := Keel.crossing Z.toChart Z.valid hd Z.widths hr
  have he' : W.H.move (u+s-x l) (cell P p x z o 0 (y-L p z l-z l)) =
      cell P p x z j v (b-L p z j) := by
    unfold cell at hh ⊢
    rw [hq.follow Z.toChart hu hr] at hh
    rwa [add_zero]
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ x ⟨l,Finset.mem_univ l⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((0+(u+s-x l))/x m)
  have ha : u+s-x l < x l := by linarith only [hu.2,hs.2]
  obtain ⟨U,hU,h⟩ := Keel.read Z hd (fun j ↦ hm j (Finset.mem_univ j)) ho ht
    ⟨le_rfl,Z.widths o⟩ hv he' (by rw [zero_add]; exact sub_nonneg.mpr hl)
    ((div_lt_iff₀ (Z.widths m)).mp hn)
    (or_iff_not_imp_left.mpr fun e ↦ by rw [not_not.mp e,zero_add]; exact ha) ha.le
  rw [show u+s-v-x l = spanLen U x by linarith only [h]]
  exact Mute.span hU

end PathCost
end Riding
end Defect
end PMix.Fixed
