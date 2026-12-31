module

public import PCoeff.CoilUpper
public import PCoeff.PrismIncident

/-! # The winner and loser occur in opposite orders -/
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

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


namespace Coil
variable {P Q X Y L R M N : List (Fin k)}

variable {n m : ℕ} {J K P₁ P₂ Q₁ Q₂ : List (Fin k)}

open PMix.Fixed.RankBand.Relay.Loft.Reflected
variable {v : Fin k → ℝ}

open PMix.Fixed.RankBand.Relay PMix.Window

open PMix.Fixed.RankBand RankBand.Relay.Loft PMix.Fixed.Absolute.Frame
variable {E : Arrow (Fin k)} {H I : Matrix (Fin k) (Fin k) ℝ}


theorem incident (hp : p.Valid) (h : Step p E q) :
    form p E.winner E.loser = 1 ∨ form p E.winner E.loser = -1 := by
  obtain ⟨s,a,b⟩ := E
  obtain ⟨hn,A,B,C,_,_,ht,_⟩ := h
  have hf (i) := hp.2.2 i
  have hu := hp.1
  have hv := hp.2.1
  cases s <;> simp only [orient,← List.cons_append,← List.append_assoc] at ht
  · subst p
    right
    rw [basis_form,height_eq,Suspend.up,dn,Pairs.before_last hu (hf b).1 hn,
      Pairs.counts_last hv (hf a).2 hn.symm,zero_add]
  · subst p
    left
    rw [basis_form,height_eq,Suspend.up,dn,Pairs.counts_last hu (hf a).1 hn.symm,
      Pairs.before_last hv (hf b).2 hn,neg_zero,add_zero]

theorem incident_sum (hp : p.Valid) (h : Step p E q) :
    upper p E.loser E.winner + upper p E.winner E.loser = 1 := by
  have hh : form p E.loser E.winner = -form p E.winner E.loser :=
    congrFun (congrFun (skew hp) E.winner) E.loser
  rcases incident hp h with he|he <;> norm_num [upper,hh,he]

end Coil
end Hinge
end Prism
end PMix.Fixed
