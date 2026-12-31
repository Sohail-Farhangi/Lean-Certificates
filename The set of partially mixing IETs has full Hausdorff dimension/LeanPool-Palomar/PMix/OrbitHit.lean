module

public import PMix.StationaryThin

/-! # A useful consequence of separation: no orbit lies in a simple hyperplane -/
@[expose] public section
noncomputable section
open Matrix Set Module
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {ι : Type*} {A : ι → Square k} {a b x y : Row k}

def trapped (A : ι → Square k) (a b : Row k) :=
  ⨅ w : List ι, pull (multiply A w) (LinearMap.ker (test a b))

theorem trapped_iff {z : Blade k} :
    z ∈ trapped A a b ↔ ∀ w : List ι, test a b (push (multiply A w) z) = 0 := by
  rw [trapped,Submodule.mem_iInf]
  rfl

theorem trapped_le (A : ι → Square k) (i : ι) (a b : Row k) :
    trapped A a b ≤ pull (A i) (trapped A a b) := by
  intro z hz
  change push (A i) z ∈ trapped A a b
  refine trapped_iff.mpr fun w ↦ ?_
  rw [← push_mul]
  exact trapped_iff.mp hz (i::w)

theorem Separating.hit (h : Separating A) (hA : ∀ i, IsUnit (A i))
    (ha : cross a b ≠ 0) (hx : cross x y ≠ 0) :
    ∃ w : List ι, test a b (cross (x ᵥ* multiply A w) (y ᵥ* multiply A w)) ≠ 0 := by
  by_contra! hn
  have hp : Thin (trapped A a b) := by
    refine ⟨a,b,ha,?_⟩
    intro z hz
    have he := trapped_iff.mp hz []
    rw [show multiply A [] = 1 from rfl,push_one] at he
    exact he
  have hv (i : ι) : MapsTo (pull (A i)) {trapped A a b} {trapped A a b} := by
    rintro _ rfl
    exact (Submodule.eq_of_le_of_finrank_eq (trapped_le A i a b)
      (pull_rank (hA i) _).symm).symm
  apply hx
  apply h _ (finite_singleton _) hv _ (mem_singleton _) hp
  apply trapped_iff.mpr
  intro w
  rw [push_cross]
  exact hn w

end PMix.Wedge
