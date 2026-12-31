module

public import PCoeff.CoilDivide
public import PCoeff.LoftRows

/-! # Removing the two exterior letters from a height-kernel equation -/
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


theorem axis_mass (h : Axis p a b X Y) (hv : height p v = 0) :
    v a = ∑ i, v i ∧ v b = ∑ i, v i := by
  have ha := RankBand.Relay.Loft.right_end (R:=b::Y) (w:=a) h.1.2.1 (fun i ↦ (h.1.2.2 i).2) h.2.2.2 v
  have hb := RankBand.Relay.Loft.right_end (R:=a::X) (w:=b) h.1.1 (fun i ↦ (h.1.2.2 i).1) h.2.2.1 v
  have ht := congrFun hv a
  have hu := congrFun hv b
  rw [height_eq,Suspend.up,dn,Pi.zero_apply,h.2.2.1,position,ite_eq_left rfl] at ht
  rw [height_eq,Suspend.up,dn,Pi.zero_apply,h.2.2.2,position,ite_eq_left rfl] at hu
  constructor <;> linarith

theorem inner (h : Axis p a b X Y) (hv : height p v = 0) :
    Aligned X Y v := by
  intro i hi
  obtain ⟨hi',hi''⟩ := h.mid hi
  obtain ⟨h₁,h₂⟩ := axis_mass h hv
  have ht := congrFun hv i
  rw [height_eq,Suspend.up,dn,Pi.zero_apply,h.2.2.1,h.2.2.2,position,ite_eq_right hi',
    position,ite_eq_right hi'',position_in _ _ hi,position_in _ _ (h.perm.mem_iff.mp hi)] at ht
  linarith only [ht,h₁,h₂]

end Coil
end Hinge
end Prism
end PMix.Fixed
