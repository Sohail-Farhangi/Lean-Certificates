module
public import Revision.CircleWord
public import Revision.Mixer

/-! Synchronize the advance at one and at every selected time. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


open Tower FiniteRotation
variable {T b k : ℕ} {δ ε : ℝ} (W : RealWord T b k δ ε)

theorem read_clock (ht : 0 < T) (hb : 0 < b) (hd : b ∣ T) :
    ∃ f : Torus → Spin, Continuous f ∧ ∀ d ∈ insert 1 W.S, ∀ u,
      dist (f (d • root W.N + u)) (rot (root b)*f u) < δ := by
  obtain ⟨F,hF,h⟩ := read_signal W
  obtain ⟨l,hl⟩ := hd.trans W.divides
  have hl' : 0 < l := Nat.pos_of_mul_pos_left (by rw [← hl]; exact W.pos : 0 < b*l)
  have hlk : l • root W.N = root b := by rw [hl,root_link hb hl']
  let f (u : Torus) := rot (l • u)*F u
  refine ⟨f,(rot_cont.comp (continuous_id.nsmul _)).mul hF,fun d hD x => ?_⟩
  obtain ⟨u,rfl⟩ := (QuotientAddGroup.mk_surjective x)
  unfold f
  rw [read_shift W h,h, smul_add,smul_comm l d,hlk,rot_add,← mul_assoc (rot (root b))]
  rcases hD with rfl | hS
  · rw [one_smul,spin_left]
    have hv := W.slow (W.N*u) 1 (by norm_num; exact_mod_cast ht)
    simpa using hv
  have hz : d • root b = 0 := by
    obtain ⟨l',hl'⟩ := hd.trans (W.legal d hS).2.1
    rw [hl',mul_comm,mul_smul,root_order hb,smul_zero]
  rw [hz,← rot_add,zero_add,← rot_add,add_comm (root b),rot_add,mul_assoc,spin_left]
  exact W.act _ d hS

end Katznelson.Sampler
end
