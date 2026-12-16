module
public import Katznelson.CutAssembly

/-! Pass directly from the two local address lists to regularity of the finite names. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {V : ℕ → ℕ}

structure Print (V : ℕ → ℕ) where
  pic : Canvas
  low : ℤ → ∀ i, Fin (V i)
  rep : ∀ a i, ((low a i).val : ℤ) = (pic.view a).w i

def Print.stream (U : Print V) : Stream V := fun a =>
  (U.pic.color a,choice (U.pic.cut a) (U.pic.view a),U.low a)

def display (P : ℕ → Print V) := fun n => (P n).stream

def Encodes (P : ℕ → Print V) (D : Archive) : Prop :=
  (∀ r ∈ D.records, ∀ᶠ n in atTop, ∀ t, (P n).pic.Addressed t (t+r.d) {r} (spike r.first)) ∧
  ∀ r s, D.Compatible r s → ∀ᶠ n in atTop, ∀ t,
    (P n).pic.Addressed t (t+(r.d-s.d)) {r,s} (fun i => spike r.first i - spike s.first i)

theorem encoded {D : Archive} {P : ℕ → Print V} (d : Encodes P D) :
    Regular D (display P) := by
  constructor
  · intro r hr
    filter_upwards [d.1 _ hr] with n hn
    intro t he
    exact Canvas.single _ _ (hn t) he.symm
  rintro _ ⟨r,s,h,rfl⟩
  filter_upwards [d.2 r s h] with n hn
  exact Canvas.proper r s h.2.2.2.2 hn

theorem digit_print (P : ℕ → Print V) (n i : ℕ) (t : ℤ) :
    digit i (move V t (display P n)) = ((P n).pic.view t).w i := by
  change (((P n).low (0+t) i).val:ℤ) = _
  rw [zero_add,(P n).rep]

end Katznelson.Limit
end
