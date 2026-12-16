module
public import Katznelson.Hopf
public import Katznelson.Tensor

/-! A frame stores the finite prefix, as a function of base time
and an arbitrary terminal. The result is a whole column of states.
Only the rows through k will be used at depth k. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

structure Frame where
  T : ℕ
  initial : 4 ≤ T
  b : ℕ
  order : 2 ≤ b
  F : ℕ → ℤ → Spin → Spin
  cont : ∀ a x, Continuous (F a x)
  per : ∀ a, Function.Periodic (F a) T
  rotates : ∀ x w, F 0 x (rot (root b)*w) = rot (root 4)*F 0 x w

namespace Frame
variable (A : Frame)

def start : Frame where
  T := 4
  initial := le_rfl
  b := 4
  order := by decide
  F := fun _ _ w => w
  cont := fun _ _ => continuous_id
  per := fun _ _ => rfl
  rotates := fun _ _ => rfl

theorem pos : 0 < A.T := (by decide : 0 < 4).trans_le A.initial

def res (x : ℤ) : Fin A.T :=
  ⟨(x%A.T).toNat,by
    have h := A.pos
    have := Int.emod_lt_of_pos x (by positivity : (0:ℤ) < A.T)
    omega⟩

def join (P : Fusion A.b) (q : Spin × Spin × Spin) := P.P q.1 q.2.1 * q.2.2

theorem join_cont (P : Fusion A.b) : Continuous (A.join P) :=
  (P.cont.comp (continuous_fst.prodMk continuous_snd.fst)).mul continuous_snd.snd

theorem by_res (a : ℕ) (x : ℤ) : A.F a (A.res x).val = A.F a x := by
  have hp := A.pos
  have h : (0:ℤ) ≤ x%A.T := Int.emod_nonneg _ (by positivity)
  change A.F a (((x%A.T).toNat:ℕ):ℤ) = _
  rw [Int.toNat_of_nonneg h,Int.emod_def,mul_comm]
  simpa [zsmul_eq_mul] using (A.per a).sub_zsmul_eq (x := x) (x / A.T)

theorem modulus (P : Fusion A.b) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v h h' w : Spin, dist u v < δ → dist h h' < δ →
      ∀ a ≤ k, ∀ t : ℤ, dist (A.F a t (P.P u w*h)) (A.F a t (P.P v w*h')) ≤ ε := by
  let g (q : Spin × Spin × Spin) (i : Fin (k+1) × Fin A.T) :=
    A.F i.1.val i.2.val (A.join P q)
  have hc : Continuous g := continuous_pi fun i => (A.cont _ _).comp (A.join_cont P)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) ε he
  refine ⟨δ,hδ,fun u v z z' w hu hz a ha t => ?_⟩
  have hh : dist (u,w,z) (v,w,z') < δ := by
    simp [Prod.dist_eq,hu,hz]
  have ht := (dist_le_pi_dist (g (u,w,z)) (g (v,w,z')) (⟨a,by omega⟩,A.res t)).trans
    (h hh).le
  simpa only [g,A.by_res,join] using ht

end Frame

end Katznelson.Tower
end
