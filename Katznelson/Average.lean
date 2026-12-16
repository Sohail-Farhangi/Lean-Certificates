module
public import Katznelson.SliceBound

/-! The hidden prefix terminator disappears by left invariance. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
open MeasureTheory Finset
open scoped ENNReal

namespace Chain
variable (C : Chain)

def trial (F : C.Names → ℝ) (j : ℕ) (p : C.Names) :=
  mean (fun l => F (C.shift (C.gap j l) p))

def baseline (F : C.Names → ℝ) (j : ℕ) (v : ZMod (C.A j).T) :=
  ∫ u, F (C.sample j v.val u) ∂Spacer.law

theorem time_eq (j : ℕ) (x : ℤ) : C.time j x = ((x:ZMod (C.A j).T).val:ℤ) := by
  have hp := (C.A j).pos
  rw [time,Frame.res]
  change (((x%(C.A j).T).toNat:ℕ):ℤ) = _
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact (ZMod.val_intCast x).symm

theorem sample_cont (j : ℕ) (x : ℤ) : Continuous (C.sample j x) :=
  continuous_const.prodMk (continuous_pi fun a => continuous_pi fun t => (C.A j).cont a (x+t))

theorem trial_cont {F : C.Names → ℝ} (hF : Continuous F) (j : ℕ) :
    Continuous (C.trial F j) := by
  unfold trial mean
  exact continuous_finsetSum _ fun l _ => continuous_const.mul (hF.comp (C.shift.cont (C.gap j l)))

theorem compare_avg {F : C.Names → ℝ} (hF : Continuous F) {B ε : ℝ}
    (hb : ∀ p, |F p| ≤ B) (he : 0 ≤ ε) {j : ℕ}
    (hg : ∀ p q : C.Names, C.Match j p q → |F p - F q| ≤ ε)
    {n : ℕ} (hn : j < n) (x : ℤ) :
    |C.trial F j (C.sample n x 1) - C.baseline F j (x : ZMod (C.A j).T)| ≤
      ε + C.cost j*(2*B) := by
  obtain ⟨w,hw⟩ := C.compare hn x
  let f (u : Spin) := F (C.sample j (C.time j x) u)
  have hc : Continuous f := hF.comp (C.sample_cont _ _)
  let g (l : Fin (C.E j).H.m) := F (C.shift (C.gap j l) (C.sample n x 1))
  have hk (l : Fin (C.E j).H.m) (y : Spin)
      (hy : dist ((C.E j).H.h (x+C.gap j l)) y < (C.E j).δ) :
      |g l - f (C.carrier j x w * y)| ≤ ε := by
    unfold g
    rw [C.advance]
    exact hg _ _ (hw l y hy)
  have ht := coupled_bound (lt_of_lt_of_le (by decide : 0 < 2) (C.E j).H.long)
    ((C.E j).H.sample x) g (fun y => f (C.carrier j x w*y))
    (hc.comp (continuous_const.mul continuous_id)) (fun _ => hb _)
    (fun _ => hb _) he hk
  rw [integral_mul_left_eq_self] at ht
  unfold f at ht
  rw [C.time_eq] at ht
  exact ht

theorem estimate {F : C.Names → ℝ} (hF : Continuous F) {B ε : ℝ}
    (hb : ∀ p, |F p| ≤ B) (he : 0 ≤ ε) {j : ℕ}
    (hg : ∀ p q : C.Names, C.Match j p q → |F p - F q| ≤ ε) (p : C.omegaSpace) :
    |C.trial F j p - C.baseline F j (p.val.1 j)| ≤ ε + C.cost j*(2*B) := by
  have hbase : Continuous (fun q : C.Names => C.baseline F j (q.1 j)) :=
    (continuous_of_discreteTopology (f := C.baseline F j)).comp ((continuous_apply j).comp continuous_fst)
  exact C.transfer (isClosed_le (((C.trial_cont hF j).sub hbase).abs) continuous_const)
    (j+1) (fun _ hn => C.compare_avg hF hb he hg hn) p

end Chain

end Katznelson.Tower
end
