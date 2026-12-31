module

public import PCoeff.InkPath

/-! # Positive roof vectors prevent an increase on any kernel edge -/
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

variable {v : Fin k → ℝ}

namespace Ink
variable {F' : ℝ → ℝ} {n : ℕ} {y : Fin k → ℝ} {C D E : List (Fin k)}


def paint (p : Rows (Fin k)) (v : Fin k → ℝ) (f : ℝ → ℝ) (i : Fin k) :=
  f (position p.top v i + v i) - f (position p.top v i)

theorem sides (hv : height p v = 0) (j : Fin k) :
    position p.top v j = position p.bottom v j := by
  have hh := congrFun hv j
  rw [height_eq,Suspend.up,dn,Pi.zero_apply] at hh
  linarith

theorem coat (hp : p.Valid) (hv : height p v = 0) (f : ℝ → ℝ) :
    height p (paint p v f) = 0 ∧
    ∑ i, paint p v f i = f (∑ i, v i) - f 0 := by
  obtain ⟨ht,ht'⟩ := path (a:=0) (x:=v) (y:=paint p v f) (F':=f)
    hp.1 (by intro i _; simp only [paint,zero_add])
  have hb := (path (a:=0) (x:=v) (y:=paint p v f) (F':=f)
    hp.2.1 (by intro i _; simp only [paint,zero_add,sides hv])).2
  constructor
  · funext i
    rw [height_eq,Suspend.up,dn,ht' i (hp.2.2 i).1,hb i (hp.2.2 i).2,sides hv,add_neg_cancel]
    rfl
  rwa [zero_add,spanLen_full hp.1 (fun i ↦ (hp.2.2 i).1),
    spanLen_full hp.1 (fun i ↦ (hp.2.2 i).1)] at ht

theorem positive_zero (hp : p.Valid) (hv : height p v = 0)
    (hz : ∀ i, 0 < height p z i) (hn : ∀ i, 0 ≤ v i) : v = 0 := by
  funext i
  apply le_antisymm _ (hn i)
  have hh : height p z i * v i ≤ height p z ⬝ᵥ v :=
    Finset.single_le_sum (f:=fun j ↦ height p z j * v j)
      (fun j _ ↦ mul_nonneg (hz j).le (hn j)) (Finset.mem_univ i)
  rw [orthogonal hp hv] at hh
  exact nonpos_of_mul_nonpos_right hh (hz i)

theorem flat (hp : p.Valid) (hv : height p v = 0) (hz : ∀ i, 0 < height p z i)
    (f : ℝ → ℝ) (he : ∀ i, 0 ≤ paint p v f i) :
    f (∑ i, v i) = f 0 ∧ ∀ i, f (position p.top v i) = f 0 := by
  obtain ⟨ha,hb⟩ := coat hp hv f
  have h := positive_zero hp ha hz he
  simp only [h,Pi.zero_apply,Finset.sum_const_zero] at hb
  refine ⟨sub_eq_zero.mp hb.symm,fun i ↦ ?_⟩
  have hm := (path (a:=0) (x:=v) (y:=paint p v f) (F':=f)
    hp.1 (by intro j _; simp only [paint,zero_add])).2 i (hp.2.2 i).1
  rw [h,zero_add] at hm
  have hh : position p.top 0 i = 0 := by
    induction p.top with
    | nil => rfl
    | cons j A ih => simp [position,ih]
  exact sub_eq_zero.mp (hm.symm.trans hh)

end Ink

end Hinge

end Prism
end PMix.Fixed
