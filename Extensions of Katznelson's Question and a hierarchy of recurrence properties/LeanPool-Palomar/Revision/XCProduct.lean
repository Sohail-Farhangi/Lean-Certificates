module
public import Revision.Pointwise

/-! Prescribing points in different systems at once, allowing different signed multiples. Minimality need not hold on the product. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Drive Hull
variable {ι : Type} {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    (T : ∀ i, System (Y i)) (m : ι → ℤ)

def tracks : System (∀ i, Y i) where
  run n x i := T i (m i * n) (x i)
  zero x := funext fun i => by rw [mul_zero,(T i).zero]
  add a b x := funext fun i => by rw [mul_add,(T i).add]
  cont n := continuous_pi fun i => ((T i).cont _).comp (continuous_apply i)

theorem tracks_distal (hd : ∀ i, Distal (T i)) : Distal (tracks T m) := by
  intro x y z hz
  funext i
  apply hd i _ _ (z i)
  refine Set.MapsTo.closure ?_
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)) hz
  rintro _ ⟨n,rfl⟩
  exact ⟨m i*n,rfl⟩


end Katznelson.ZeroCase
end
