module
public import Katznelson.RouteCompare

/-! The exact comparison and the residue table for a single directed record. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette Layout
variable {S : Set Profile} {P : Plan S} {A : Fleet}

variable (F : Layout A) (h : Ready A) (D : ℕ → ℕ) {n : ℕ} {a b : Digits}

theorem solo (r : Hop P A) (hr : r.l < n)
    (hx : ∀ t < n, b.x t = a.x t + if t = r.l then r.high h else 0)
    (hd : ∀ t < n, b.d t = a.d t) :
    ∃ u, Comparison (F.cut P n a) {r.record h D} (F.view P h n a) u (F.view P h n b) := by
  have he := r.release h F hr hx hd
  apply compare P F h D
  · rintro v hv
    obtain rfl := Set.mem_singleton_iff.mp hv
    obtain ⟨j,hj⟩ := bend he (tops h b)
    exact ⟨r,rfl,hr,.inl (r.horizontal h (by simpa using hx _ hr)),j,1,hj⟩
  · simp
  · intro t ht hs
    have hne : t ≠ r.l := (hs _ (Set.mem_singleton _)).symm
    unfold tops current
    rw [hx _ ht,ite_eq_right hne,add_zero]
  intro t _ hs
  have hn : ¬r.active t :=
    fun hu => hs _ (Set.mem_singleton _) ((enabled_iff P r.lt.le).mp hu)
  exact sub_eq_zero.mp ((congrFun he t).trans (r.out hn))

theorem balance (r : Hop P A) (t : ℕ) :
    ((if t = r.i then r.low else 0 : ℤ) : ZMod 5) = spike r.i t := by
  by_cases ht : t = r.i
  · rw [ite_eq_left ht,spike,ite_eq_left ht]
    exact phase _ _ _ _
  simp [ht,spike]

end Katznelson.Routing
end
