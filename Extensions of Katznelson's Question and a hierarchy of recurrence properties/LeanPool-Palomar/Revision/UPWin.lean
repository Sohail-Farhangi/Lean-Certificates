module
public import Revision.UPDown
public import Revision.UPZero

/-! An idempotent supplies arbitrarily many compatible partial sums. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace PET
variable {A : Register}

variable {K : Type} [TopologicalSpace K] {Y : Set (Array A K)}
    {p : Ultra} {W : Set ℤ} {F : Set A.Row}

def Win (Y : Set (Array A K)) (p : Ultra) (F : Set A.Row) :=
  ∀ U : Set (Array A K), IsOpen U → (Y ∩ U).Nonempty →
  ∀ W ∈ baseF p, ∃ s ∈ W, ∃ x ∈ Y ∩ U, ∀ r ∈ F, r ≠ 0 → shift A (diff s r) x ∈ U

def Ready (A : Register) (p : Ultra) (W : Set ℤ) (d : ℤ) :=
  d ∈ W ∧ (∀ᶠ t in baseF p, ∀ r, A.move (d+t) r = A.move t (A.move d r))

def GoodSum (A : Register) (p : Ultra) (W : Set ℤ) (d : ℤ) :=
  Ready A p W d ∧ ∀ᶠ t in baseF p, Ready A p W (d+t)

theorem start (A : Register) (hp : baseF p ≤ around) (hw : W ∈ baseF p) :
    ∀ᶠ t in baseF p, Ready A p W (0+t) := by
  filter_upwards [eventually_mem_set.mpr hw,A.compose.filter_mono hp] with t ht h
  rw [zero_add]
  exact ⟨ht,h.filter_mono hp⟩

theorem advance {d : ℤ} (hi : p+p=p) (h : ∀ᶠ t in baseF p, Ready A p W (d+t)) :
    ∀ᶠ t in baseF p, GoodSum A p W (d+t) := by
  have hh : ∀ᶠ t in baseF (p+p), Ready A p W (d+t) := by rw [hi]; exact h
  rw [Ultrafilter.eventually_add] at hh
  filter_upwards [h,hh] with t ht ht'
  exact ⟨ht,by simpa only [add_assoc] using ht'⟩

theorem schedule (hp : baseF p ≤ around) (hi : p+p=p) (hw : W ∈ baseF p)
    {D : Set ℤ} (hd : D.Finite) (hg : ∀ d ∈ D, GoodSum A p W d) :
    ∀ᶠ s in baseF p, ∀ d ∈ insert 0 D, GoodSum A p W (d+s) ∧
      ∀ r, A.move (d+s) r = A.move s (A.move d r) := by
  apply (hd.insert 0).eventually_all.mpr
  intro d h
  rcases h with rfl|h
  · exact (advance hi (start A hp hw)).and (Eventually.of_forall fun s r => by
      rw [zero_add,at_origin])
  exact (advance hi (hg _ h).2).and (hg _ h).1.2

end PET

end RegisterAction

end Katznelson.Lifting
end
