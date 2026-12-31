module

public import PCoeff.CoilDivide
public import PCoeff.CoilSilent

/-! # Even rows and the support of the interior equations -/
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


theorem EvenRow.quiet (h : EvenRow X Y) (hn : X.Nodup) (hv : Aligned X Y v) :
    ∀ i ∈ X, v i = 0 := by
  induction h with
  | nil => simp
  | @add U X Y he _ ih =>
    obtain ⟨ha,hb⟩ := cut_aligned hv hn (List.reverse_perm U).symm
    obtain ⟨h₁,h₂,_⟩ := List.nodup_append.mp hn
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact ha.silent h₁ he i hi
    exact ih h₂ hb i hi

theorem quiet_pair (h : Aligned (A ++ U ++ C) (B ++ U.reverse ++ D) v)
    (hn : (A++U++C).Nodup) (ha : EvenRow A B) (hc : EvenRow C D) :
    (∀ i ∈ A, v i = 0) ∧ (∀ i ∈ C, v i = 0) := by
  obtain ⟨h₁,h₂⟩ := cut_aligned h hn (ha.perm.append (List.reverse_perm U).symm)
  obtain ⟨hm,ht,_⟩ := List.nodup_append.mp hn
  have hh := cut_aligned h₁ hm ha.perm
  exact ⟨ha.quiet (List.nodup_append.mp hm).1 hh.1,hc.quiet ht h₂⟩

end Coil
end Hinge
end Prism
end PMix.Fixed
