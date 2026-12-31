module

public import PCoeff.MixedScreen
public import PMix.Avoids

/-! # Stationary moving bands with no prescribed symbols -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed.LocalTest

open PMix.Tree PMix.Window Real Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Dictionary ι}
  {E F : ℕ → List ι → Prop}

open Matrix PMix.Window.Mixed PMix.Wedge
open scoped Matrix
variable {k : ℕ} {A : ι → Square k} {δ : ℝ} {x y : Row k}

omit [Fintype ι] in
theorem plain (b : ℕ) (w : List ι) :
    recode (fill id (fun _ ↦ (none : Option ι))) b w = w := by
  induction w generalizing b with
  | nil => rfl
  | cons i w ih => rw [recode,ih]; rfl

def miss (T : Settings A) (h : Row k) (u : List ι) (n : ℕ) (w : List ι) :=
  failure A T.a T.η (h ᵥ* multiply A u) (band T.B (h ᵥ* multiply A u)) n w

theorem stationary {h : Row k} (q : Ready (image P.iid (fun _ ↦ id)) A h δ) :
    ∃ T : Settings A, RareTest P (miss T h) := by
  obtain ⟨T,_,ht⟩ := screen P id 2 q
  refine ⟨T, (ht (fun _ ↦ none)).weaken ?_⟩
  intro u n w hw
  refine ⟨?_,?_⟩
  · have := T.frac
    simp [sparse,imposed]
    positivity
  · rw [plain,plain]
    exact .inr hw

end PMix.Fixed.LocalTest
