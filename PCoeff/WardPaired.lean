module

public import PCoeff.WardDual
public import PCoeff.FilSplit
public import PCoeff.FilFront

/-! # Only a marked head can contribute a correction -/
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


structure Paired (G : Set ℝ) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (i w : Fin k) (d : ℝ) : Prop where
  top : ∀ m, m ≠ w → headMass G p.top x m d = 0
  bottom : ∀ m, m ≠ i → headMass G p.bottom x m d = 0

theorem Paired.vanish (h : Paired G p x i w d) (hx : ∀ m, 0 < x m)
    (hh : faced e i w → d ≤ x e.winner) : wave p e x d G = 0 := by
  by_cases he : faced e i w
  · exact wave_zero (hh he) _ _
  apply head_null _ (sub_le_self d (hx e.winner).le)
  cases hs : e.side
  · exact h.bottom _ (fun ha ↦ he (Or.inl ⟨hs,ha⟩))
  exact h.top _ (fun ha ↦ he (Or.inr ⟨hs,ha⟩))

theorem Paired.transport (h : Paired G r Y i w d) (hc : Copies p e x Y d F)
    (he : Step p e r) (hp : p.Valid) (hs : WidthStep e x Y) (hm : MeasurableSet F)
    (hg : ∀ a ∈ base Y, a ∈ F ↔ a ∈ G)
    (hh : faced e i w → d ≤ Y e.winner) :
    Paired F p x i w d := by
  have hy := (he.width_iff.mp hs).1
  have hr := he.valid hp
  have hl (A : List (Fin k)) (ha : Whole A) (m : Fin k) (c : ℝ) :
      headMass F A Y m c = headMass G A Y m c :=
    left_congr (fun _ ht ↦ hg _ (piece_subset_base ha.1 ha.2 hy m ht)) _
  have hw : wave r e Y d F = 0 := by
    rw [wave,hl _ (hr.losing _)]
    exact h.vanish hy hh
  have hb (m) := hc.pair he hp hs hm m
  simp only [hw,ite_self,add_zero,sub_zero] at hb
  have ha (m) := hc.still (he.cuts hp hs) hs m
  have ht := hl _ (show Whole r.top from hr.winning .top)
  have ht' := hl _ (show Whole r.bottom from hr.losing .top)
  cases hd : e.side
  · simp only [hd,Rows.winning,Rows.losing] at ha hb
    exact ⟨fun m hm ↦ (ha m).trans ((ht m _).trans (h.top m hm)),
      fun m hm ↦ (hb m).trans ((ht' m _).trans (h.bottom m hm))⟩
  simp only [hd,Rows.winning,Rows.losing] at ha hb
  exact ⟨fun m hm ↦ (hb m).trans ((ht m _).trans (h.top m hm)),
    fun m hm ↦ (ha m).trans ((ht' m _).trans (h.bottom m hm))⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
