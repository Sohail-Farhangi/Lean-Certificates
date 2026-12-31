module

public import PCoeff.HarborPeriod

/-! # A distinguished coefficient prevents a zero relation -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

open Prism.Hinge.Strand
variable {A G B : Set ℝ}

open PMix.Window PMix.Fixed.Absolute.Frame
variable {w o : Fin k} {L R : List (Fin k)}


theorem last_zero (hw : w ∉ L) {j : Fin k} (hj : j ∈ L++[w]) :
    position (L ++ [w]) (Pi.single w 1) j = 0 := by
  induction L with
  | nil => simp at hj; simp [position,hj]
  | cons a L ih =>
    rw [List.mem_cons,not_or] at hw
    rw [List.cons_append,List.mem_cons] at hj
    rcases hj with rfl|h
    · simp [position]
    simp [position,Pi.single_eq_of_ne (Ne.symm hw.1),ih hw.2 h]

theorem coefficient (hp : p.Valid) (ht : p.top = L++[w]) (hb : p.bottom = w::R)
    (hi : i ≠ w) (j : Fin k) (U : List (Fin k)) : 1 ≤ period p i j U w := by
  have h₀ := hp.1
  have h₁ := hp.2.1
  rw [ht] at h₀
  rw [hb] at h₁
  have hw : w ∉ L := fun h ↦ h₀.disjoint h List.mem_cons_self
  have hw' := (List.nodup_cons.mp h₁).1
  have hl (j) : position p.bottom (Pi.single w 1) j = if j=w then 0 else 1 := by
    rw [hb,position,pos_other _ hw',Pi.single_eq_same,add_zero]
  have hz (l) : position p.top (Pi.single w 1) l = 0 := by
    rw [ht]
    exact last_zero hw (ht ▸ (hp.2.2 l).1)
  have hj (l) : 0 ≤ p.jump (Pi.single w 1) l := by
    rw [Rows.jump,hl,hz]
    split <;> norm_num
  have hh := period_eq hp i j U (Pi.single w 1)
  rw [single_dotProduct,one_mul,hl,ite_eq_right hi,hz,sub_zero] at hh
  rw [hh]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hj l) (Prism.Hinge.counts_nn _ _))

end Harbor
end RankBand
end PMix.Fixed
