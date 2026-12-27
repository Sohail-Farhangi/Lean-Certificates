module

public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Szemeredi

variable {G : Type*} [Group G]

/-- The hull of the right translates of a real function, with the product topology. -/
def Orbit (c : G → ℝ) : Set (G → ℝ) := closure (range fun g : G => fun a : G => c (a * g))

def orbitPoint (c : G → ℝ) (g : G) : Orbit c :=
  ⟨fun a => c (a * g), subset_closure (mem_range_self g)⟩

def rot (c : G → ℝ) (a : G) (x : Orbit c) : Orbit c := by
  let r : (G → ℝ) → G → ℝ := fun y t => y (t * a)
  have h : Continuous r := continuous_pi fun t => continuous_apply (t * a)
  have hm : MapsTo r (range fun g : G => fun b : G => c (b * g))
      (range fun g : G => fun b : G => c (b * g)) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨a * g, funext fun t => congrArg c (mul_assoc t a g).symm⟩
  exact ⟨r x.val, hm.closure h x.property⟩

theorem rot_apply (c : G → ℝ) (a : G) (x : Orbit c) (t : G) :
    (rot c a x).val t = x.val (t * a) := rfl

theorem rot_continuous (c : G → ℝ) (a : G) : Continuous (rot c a) :=
  (continuous_pi fun t => (continuous_apply (t * a)).comp
    (continuous_subtype_val (p := fun x => x ∈ Orbit c))).subtype_mk _

theorem rot_mul (c : G → ℝ) (a b : G) (x : Orbit c) :
    rot c (a * b) x = rot c a (rot c b x) := by
  apply Subtype.ext
  funext t
  exact congrArg x.val (mul_assoc t a b).symm

theorem rot_one (c : G → ℝ) (x : Orbit c) : rot c 1 x = x := by
  apply Subtype.ext
  funext t
  exact congrArg x.val (mul_one t)

theorem rot_orbitPoint (c : G → ℝ) (a b : G) :
    rot c a (orbitPoint c b) = orbitPoint c (a * b) := by
  apply Subtype.ext
  funext t
  exact congrArg c (mul_assoc t a b)

theorem orbit_isCompact {c : G → ℝ} (hc : ∀ g, c g ∈ Set.Icc 0 1) :
    IsCompact (Orbit c) := by
  have hs : IsCompact {y : G → ℝ | ∀ t, y t ∈ Set.Icc 0 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  apply hs.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hs.isClosed
  rintro _ ⟨g, rfl⟩
  exact fun t => hc (t * g)

end Szemeredi
