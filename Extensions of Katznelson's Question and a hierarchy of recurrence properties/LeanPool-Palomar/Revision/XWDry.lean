module
public import Revision.XWPeriod
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! No nonzero element of a finitely generated abelian group is divisible by every positive integer. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory

theorem indivisible {A : Type} [AddCommGroup A] [AddGroup.FG A] (x : A)
    (h : ∀ m : ℕ, 0 < m → ∃ y : A, m • y = x) : x = 0 := by
  obtain ⟨n,ι,_,p,hp,e,⟨E⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  apply E.injective
  rw [map_zero]
  refine Prod.ext ?_ ?_
  · apply Finsupp.ext
    intro i
    let a := (E x).1 i
    change a = 0
    by_contra ha
    obtain ⟨y,hy⟩ := h (a.natAbs+1) (by omega)
    have hv : ((a.natAbs+1 : ℕ) : ℤ) ∣ a := by
      refine ⟨(E y).1 i,?_⟩
      simpa only [map_nsmul,Prod.smul_fst,Finsupp.smul_apply,nsmul_eq_mul] using
        congrArg (fun z => (E z).1 i) hy.symm
    have hi : a.natAbs+1 ∣ a.natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hv
    have hi' := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hi
    omega
  apply DirectSum.ext
  intro i
  obtain ⟨y,hy⟩ := h (p i ^ e i) (pow_pos (hp i).pos _)
  rw [← hy,map_nsmul,Prod.smul_snd]
  change ((p i ^ e i) • (E y).2) i = (0 : ZMod (p i ^ e i))
  rw [DFinsupp.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul]


end Katznelson.Lifting.Averaging.Phase
end
