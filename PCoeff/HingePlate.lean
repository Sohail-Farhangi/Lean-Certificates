module

public import PCoeff.HingeProtected
public import PCoeff.HingeFan

/-! # Removing the two large coordinates leaves small residual heights -/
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


theorem vanishes (h : ∀ m ∈ A, z m = 0) (o : Fin k) :
    position A z o = 0 := by
  induction A with
  | nil => rfl
  | cons i A ih =>
    rw [position]
    split
    · rfl
    rw [h i List.mem_cons_self,zero_add]
    exact ih (fun m hm ↦ h m (List.mem_cons_of_mem _ hm))

theorem select_left (h : (A++V).Nodup) (hi : i ∈ V) (hw : w ∈ V) (ho : o ∈ A)
    (z : Fin k → ℝ) : position (A++V) (select i w z) o = 0 := by
  rw [position_in _ _ ho]
  apply vanishes
  intro m hm
  have hn : m ≠ i := fun e ↦ h.disjoint hm (e.symm ▸ hi)
  have hn' : m ≠ w := fun e ↦ h.disjoint hm (e.symm ▸ hw)
  simp [select,hn,hn']

theorem Fan.idle (L : Fan p i j w) (hi : o ≠ i) (hj : o ≠ j) (hw : o ≠ w)
    (z : Fin k → ℝ) : height p (select i w z) o = 0 := by
  obtain ⟨A,ha⟩ := L.tail
  obtain ⟨B,hb⟩ := L.bottom
  have ht := L.valid.1
  have hu := L.valid.2.1
  have hf := L.valid.2.2 o
  rw [ha] at ht
  rw [hb] at hu
  rw [ha,hb] at hf
  simp [hi,hj,hw] at hf
  rw [height_eq,Suspend.up,dn,ha,hb,select_left ht (by simp) (by simp) hf.1,
    select_left hu (by simp) (by simp) hf.2,neg_zero,add_zero]

end Hinge

end Prism
end PMix.Fixed
