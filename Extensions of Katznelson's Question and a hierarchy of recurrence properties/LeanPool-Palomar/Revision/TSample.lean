module
public import Revision.TBottom
public import Revision.Accuracy

/-! A comparison over a complete slow cycle, uniform in the initial right translate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


open MeasureTheory Sampler
open CompactGrid hiding law

scoped instance poolMeas : MeasurableSpace Pool := borel Pool
scoped instance poolBorel : BorelSpace Pool := ⟨rfl⟩

variable {n m : ℕ}
def watched (F : C(X n,ℝ)) (ψ : Motion (X n)) : C(X n × Fiber n,ℝ) :=
  ⟨fun x => F (ψ.home (x.1.1,x.1.2*x.2)),
    F.continuous.comp (ψ.home.continuous.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.mul continuous_snd)))⟩

def reference (F : C(X n,ℝ)) (ψ : Motion (X n)) (b : Base) :=
  ∫ y, F (ψ.home (b,y)) ∂CompactGrid.law

theorem sample {F : C(X n,ℝ)} {ψ : Motion (X n)} {δ ε : ℝ} (ht : Sampler.Tests (watched F ψ) δ ε)
    (he : 0 < ε) {a : ℝ} (ha : a ≤ δ) (hd : 0 < δ) (hm : 0 < m)
    (b : Base) (z : Fiber n) (B : Fin m → Base) (u : Fin m → Fiber n)
    (hb : ∀ l, dist (B l) b < δ) (hc : Coupled CompactGrid.law u a a) :
    |mean (fun l => F (ψ.home (B l,u l*z))) - reference F ψ b| ≤ ε := by
  have : (CompactGrid.law (G:=Fiber n)).IsMulRightInvariant := law_right
  let f := fun y => F (ψ.home (b,y))
  have hf : Continuous f := F.continuous.comp
    (ψ.home.continuous.comp (continuous_const.prodMk continuous_id))
  have hi : reference F ψ b = ∫ y, f (y*z) ∂CompactGrid.law := by
    rw [integral_mul_right_eq_self]; rfl
  have hw (x) : |watched F ψ x| ≤ ‖watched F ψ‖ := (watched F ψ).norm_coe_le_norm x
  rw [hi]
  refine (coupled_bound hm hc _ (fun y => f (y*z)) (hf.comp (continuous_id.mul continuous_const))
    (fun l => hw ((B l,u l),z)) (fun y => hw ((b,y),z)) (half_pos he).le ?_).trans ?_
  · intro l y hy
    apply ht.1 ((B l,u l),z) ((b,y),z)
    simp only [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨⟨by linarith [hb l],by linarith⟩,by positivity⟩
  linarith [ht.2,mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 2*‖watched F ψ‖)]

end Katznelson.Stack
end
