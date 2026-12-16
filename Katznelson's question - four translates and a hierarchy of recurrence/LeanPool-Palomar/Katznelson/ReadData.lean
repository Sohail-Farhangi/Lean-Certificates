module
public import Katznelson.CarryCuts
public import Katznelson.Statements

/-! The strong and weak tests of Section 13. The read field concerns a *single* step away from all the cuts. -/
@[expose] public section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] {T : System X} {D : Archive} {L : ℕ → ℕ}
abbrev Code := Bool → ZMod 5
def unit (a : Bool) : Code := fun b => if a = b then 1 else 0

theorem unit_inj : Function.Injective unit := by
  intro a b e
  by_contra h
  have he := congrFun e b
  simp [unit,h] at he
  exact (by decide : (0 : ZMod 5) ≠ 1) he

structure Lens (X : Type) [TopologicalSpace X] where
  J : X → ℕ
  Z : X → Code
  closed : ∀ a, IsClosed {w : X × X | J w.1 = J w.2 ∧ Z w.2 - Z w.1 = unit a}
  loose : ∀ a, IsClosed {w : X × X | J w.1 = J w.2 → Z w.2 - Z w.1 = unit a}

namespace Lens
variable (P : Lens X)

def test (a : Bool) := {w : X × X | P.J w.1 = P.J w.2 ∧ P.Z w.2 - P.Z w.1 = unit a}
def safe (a : Bool) := {w : X × X | P.J w.1 = P.J w.2 → P.Z w.2 - P.Z w.1 = unit a}

def Rule (D : Archive) (T : System X) :=
  ∀ r ∈ D.records, ∀ x, (x,T r.d x) ∈ P.safe r.bit

theorem in_safe (r : P.Rule D T) (k : ℕ) (a : Bool) : D.relation T k a ⊆ P.safe a := by
  have h : D.powers T k a 0 ⊆ P.safe a := by
    rintro ⟨x,y⟩ ⟨d,⟨p,hp,_,rfl,_,rfl⟩,h⟩
    change T p.d x = y at h
    rw [← h]
    exact r _ hp x
  exact (iInter_subset _ 0).trans (closure_minimal h (P.loose a))

end Lens

structure Reader (P : Lens X) (T : System X) (D : Archive) (L : ℕ → ℕ) where
  b : ℕ → X → Profile
  w : ℕ → X → ℤ
  V : ℕ → ℕ
  M : ℕ → ℕ
  lo : ℕ → ℤ
  hi : ℕ → ℤ
  lt : ∀ i x, w i x < V i
  rare : Tendsto (fun i => (M i : ℝ≥0∞) / V i) atTop (𝓝 0)
  read : ∀ i x, w i x + M i < V i →
    Carry.lowTag (V i) (lo i) (hi i) (w i x + M i) =
      Carry.lowTag (V i) (lo i) (hi i) (w i x) →
    (x,T (L i) x) ∈ P.test (b i x (D.question i))

end Katznelson.Reading
end
