module
public import Revision.ZABunch
public import Revision.ZAPGeometry

/-! Allow both the original and moved label while keeping each branch separate from all other branches. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
open Branch
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R}
namespace Drift
variable (F : Drift φ) {Y : Base φ} {p q r : Poly} {i j : ℕ}
variable {F} {d : ℕ} {Q W : Set Poly} {x y z : R}
def Comes (q : Poly) (n : ℤ) (Q W : Set Poly) :=
  ∀ r ∈ W, ∃ p ∈ Q, r = p ∨ r = spin q n p

theorem Comes.next {n : ℤ} (h : Comes q n Q W) (hf : Fresh i q Q) : Next Q q W := by
  intro r hr
  obtain ⟨a,ha,e⟩ := h _ hr
  refine ⟨a,ha,fun h' => hf _ ha (h' ▸ Branch.Near.refl _ _),?_⟩
  intro t ht
  rcases e with rfl|rfl
  · exact Branch.Near.refl _ _
  exact lower _ ht

theorem fresh_pair (q : Poly) (h : Fresh i p Q) (hf : Q.Finite) :
    ∀ᶠ n : ℤ in atTop, ∀ W, Comes q n Q W → Fresh i p W ∧ Fresh i (spin q n p) W := by
  have hx : ∀ᶠ n : ℤ in atTop, ∀ r ∈ Q,
      ¬ Branch.Near (i+1) (spin q n p) r ∧ ¬ Branch.Near (i+1) (spin q n r) p :=
    (eventually_all_finite hf).mpr fun r hr => (avoid (h r hr)).and (avoid (fun hp => h r hr hp.symm))
  filter_upwards [hx] with n hn W hw
  constructor
  · intro r hr
    obtain ⟨b,hb,rfl|rfl⟩ := hw _ hr
    · exact h r hb
    exact fun he => (hn b hb).2 he.symm
  intro r hr
  obtain ⟨b,hb,rfl|rfl⟩ := hw _ hr
  · exact (hn r hb).1
  exact fun he => h b hb (preserve_spin he)
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
