module
public import Revision.XKZSafe
public import Revision.XKZFlip

/-! The digit word is periodic, unchanged by old shifts on the safe
positions, and shifted by v-u under the new distances. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

open Hamming
variable {m L : ℕ} {p B : ℤ}
def track (p B : ℤ) (j : Fin m → Fin L) (x : ℤ) : Word m 2 :=
  fun i => digit B (scale p B i.val) (j i) x

theorem grow (hp : 0 < p) (hb : 0 < B) (n : ℕ) : p ≤ scale p B n := by
  induction n with
  | zero => simp [scale]
  | succ i ih =>
    rw [next]
    exact ih.trans (le_mul_of_one_le_left (hp.le.trans ih) (by omega))

theorem period (hp : 0 < p) (hb : 0 < B) (j : Fin m → Fin L)
    (x y : ℤ) (hy : scale p B m ∣ y) : track p B j (x+y) = track p B j x := by
  funext i
  have hs := scale_dvd (p:=p) (B:=B) (i:=i.val+1) (m:=m) i.isLt
  rw [next] at hs
  exact fixed (hp.trans_le (grow hp hb _)) hb (j i) x (hs.trans hy)

theorem unchanged (hp : 0 < p) (hb : 0 < B) {j : Fin m → Fin L}
    {x y : ℤ} (hs : safe p B j x) (hy : |y| < p) : track p B j (x+y) = track p B j x :=
  funext fun i => still (hp.trans_le (grow hp hb _)) hb (hs i) (hy.trans_le (grow hp hb _))

theorem advances (hp : 0 < p) (hb : 0 < B) {j : Fin m → Fin L}
    {x : ℤ} (hs : safe p B j x) (a b z : Word m 2) :
    track p B j (x+(addr p B b-addr p B a)) + z =
      track p B j x + z + (b-a) := by
  rw [add_right_comm (track p B j x)]
  exact congrArg (· + z) (funext fun i => address hp hb i a b _ (hs i))

end Katznelson.Correspondence.Kriz
end
