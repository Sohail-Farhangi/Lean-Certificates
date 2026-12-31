module

public import PCoeff.CoilInner
public import PCoeff.CoilQuiet

/-! # Charts with no odd interior block have trivial kernel -/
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


theorem axis_nodup (h : Axis p a b X Y) : X.Nodup := by
  have hn := h.1.1
  rw [h.2.2.1] at hn
  exact (List.nodup_append.mp (List.nodup_cons.mp hn).2).1

theorem trivial (h : Axis p a b X Y) (he : EvenRow X Y) : Faithful p := by
  intro v hv
  have hs := he.quiet (axis_nodup h) (inner h hv)
  obtain ⟨ha,hb⟩ := axis_mass h hv
  have ht := spanLen_full h.1.1 (fun i ↦ (h.1.2.2 i).1) v
  rw [h.2.2.1,← List.cons_append,spanLen_append] at ht
  have hz := zero_span hs
  simp only [spanLen,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at ht hz
  funext i
  rw [Pi.zero_apply]
  by_cases hi : i = a
  · subst i; linarith
  by_cases hj : i = b
  · subst i; linarith
  exact hs i (h.mem hi hj).1

end Coil
end Hinge
end Prism
end PMix.Fixed
