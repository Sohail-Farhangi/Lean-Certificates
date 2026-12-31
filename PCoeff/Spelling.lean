module

public import PCoeff.GapMoment
public import PCoeff.Gauge
public import PMix.FactorMarker
public import PMix.ReturnSection
public import Mathlib.Data.List.OfFn

/-! # Spelling pressure words in the Rauzy alphabet -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}


abbrev Block (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) (n : ℕ) :=
  Word (Gaps r A J) n

def spell (w : Block r A J n) := Rauzy.expand (List.ofFn w)

theorem spell_nil (w : Block r A J 0) : spell w = [] := by
  simp [spell,Rauzy.expand]

theorem spell_one (w : Block r A J 1) :
    spell w = Rauzy.segment A J (w 0).val := by
  simp [spell,List.ofFn_succ,Rauzy.expand]

theorem spell_append (u : Block r A J n) (w : Block r A J m) :
    spell (Fin.append u w) = spell u ++ spell w := by
  simp only [spell,List.ofFn_fin_append,Rauzy.expand,List.flatMap_append]

theorem expand_walk (hA : Walk r A r) (hJ : Walk r J r) (w : List (Gaps r A J)) :
    Walk r (Rauzy.expand w) r := by
  induction w with
  | nil => exact .nil _
  | cons i w ih =>
    exact (segment_walk hA hJ i.property.1).append ih

theorem walk (hA : Walk r A r) (hJ : Walk r J r) (w : Block r A J n) :
    Walk r (spell w) r := expand_walk hA hJ (List.ofFn w)

theorem ends (w : List (Gaps r A J)) (h : w ≠ []) :
    ∃ t, Rauzy.expand w = J ++ t ++ A := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    by_cases hw : w = []
    · subst w
      exact ⟨i.val,by simp [Rauzy.expand,Rauzy.segment]⟩
    obtain ⟨t,ht⟩ := ih hw
    refine ⟨i.val ++ A ++ J ++ t,?_⟩
    change Rauzy.segment A J i.val ++ Rauzy.expand w = _
    rw [ht,Rauzy.segment]
    simp only [List.append_assoc]

theorem spelling (w : Block r A J n) (hn : 0 < n) :
    ∃ t, spell w = J ++ t ++ A :=
  ends _ (by intro h; exact hn.ne' (by simpa using congrArg List.length h))

end Return

end PMix.Fixed
