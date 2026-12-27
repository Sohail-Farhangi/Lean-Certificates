module
public import Revision.Distal

/-! Products of arbitrary signed linear time changes preserve distality. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {Y : Type} [TopologicalSpace Y] (T : System Y) {k : ℕ} (m : Fin k → ℤ)

def vectors : System (Fin k → Y) where
  run n x i := T (m i * n) (x i)
  zero x := funext fun i => by rw [mul_zero,T.zero]
  add a b x := funext fun i => by rw [mul_add,T.add]
  cont n := continuous_pi fun i => (T.cont _).comp (continuous_apply i)

theorem vectors_distal (hd : Drive.Distal T) : Drive.Distal (vectors T m) := by
  intro x y z hz
  ext i
  apply hd _ _ (z i)
  refine MapsTo.closure ?_
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)) hz
  rintro _ ⟨n,rfl⟩
  exact ⟨m i*n,rfl⟩

end Katznelson.Hull
end
