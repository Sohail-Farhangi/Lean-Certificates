module
public import Revision.TBeat
public import Revision.TBalance

/-! Averaging over tall arithmetic progressions at a single residue. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


open Sampler CompactGrid
variable {n j : ℕ} {a δ ε : ℝ}

theorem seek (R : Tempo (G:=Fiber n) (drum.T j) a a)
    (F : C(X n,ℝ)) (ψ : Motion (X n)) (hψ : Tri ψ 0)
    (hd : 0 < δ) (he : 0 < ε) (ht : Sampler.Tests (watched F ψ) δ (ε/2))
    (ha : a ≤ δ) (hj : ∀ x y, drum.coord j x = drum.coord j y → dist x y < δ) :
    Balanced (chart (ψ*gauge (clock_cont R))) F ε := by
  have hm : 0 < R.m := lt_of_lt_of_le (by decide : 0 < 2) R.long
  let τ := gauge (clock_cont R)
  refine ⟨j,R.m,hm,fun w => reference F ψ (drum.point w.val),fun x => ?_⟩
  obtain ⟨y,rfl⟩ := (ψ*τ).home.surjective x
  let N := drum.T j
  let V := drum.point (drum.coord j y.1).val
  let B := fun l : Fin R.m => drum.point ((l.val*N:ℕ):ℤ) + y.1
  let b : ℤ := (drum.coord (R.m*N) y.1).val
  have hb (l : Fin R.m) : dist (B l) V < δ := hj _ _
    ((stay _ (dvd_mul_left _ l.val)).trans (drum.realize j y.1).symm)
  have hh := (sample ht (half_pos he) ha hd hm V y.2 B _ hb (R.sample b)).trans_lt
    (half_lt_self he)
  have h0 : ((ψ*τ).home y).1 = y.1 := by rw [prod_home,hψ.1,zero_add]; rfl
  rw [h0]
  change |grid (tilt (ψ*τ) _) _ _ _ _ - reference F ψ V| < _
  unfold grid
  simp only [← tilt_pow,tilt_at]
  simp only [D_pow,drift_apply,prod_home,τ,gauge_apply,tick,Nat.cast_mul]
  exact hh

end Katznelson.Stack
end
