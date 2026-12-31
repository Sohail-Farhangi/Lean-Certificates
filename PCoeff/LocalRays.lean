module

public import PCoeff.LocalLaws
public import PCoeff.LocalSpec

/-! # Two independent rays with growing minors, long letters, and arithmetic safeguards -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed.LocalTest

open PMix.Tree PMix.Window Real Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Dictionary ι}
  {E F : ℕ → List ι → Prop}

open Matrix PMix.Wedge
open scoped Matrix
variable {k : ℕ} {A : ι → Square k} {δ : ℝ} {x y : Row k}

open PMix.Fixed.Boost
variable {η : Type*} [Fintype η] {ρ T : ℝ}
  {D : (ι ⊕ η) → Square k} {Q : Dictionary η}

def Pass (S : Spec D) (ρ T : ℝ) (n : ℕ) (w : List (ι ⊕ η)) :=
  S.clear n w ∧ exp (n*T) < second (multiply D w) ∧ ρ/4*n < count w

theorem combined (S : Spec D) (hp : 0 < ρ) (hl : ρ < 1)
    (h : Wide D δ) (ht : 0 < T)
    (hs : Scarce (mix P Q hp hl) (fun n w ↦ ¬ S.clear n w))
    (hf : Fast D δ (8*T) (mix P Q hp hl)) :
    Scarce (mix P Q hp hl) (fun n w ↦ ¬ Pass S ρ T n w) := by
  apply (RareTest.union hs ((Fast.rare _ h ht hf).union (count_rare P Q hp hl))).weaken
  intro u n w hn
  by_contra! he
  exact hn ⟨he.1,he.2⟩

variable [MeasurableSpace (ι ⊕ η)] [MeasurableSingletonClass (ι ⊕ η)]

theorem rays (hp : 0 < ρ) (hl : ρ < 1)
    (h : Wide D δ) (ht : 0 < T) (hg : ∀ i, LatticeAction (D i))
    (he : ∀ i a b, 1 ≤ D i a b)
    (hf : Fast D δ (8*T) (mix P Q hp hl)) :
    ∃ (S : Spec D) (N : ℕ), ∀ back : Bool,
      ∃ μ : Measure (ℕ → (ι ⊕ η)), IsProbabilityMeasure μ ∧
        Budget (mix P Q hp hl) μ ∧ ∀ᵐ ω ∂μ, Clear (Pass S ρ T) back N ω := by
  obtain ⟨S,hs⟩ := spec (mix P Q hp hl) h hg he
  exact ⟨S,laws (combined S hp hl h ht hs hf)⟩

end PMix.Fixed.LocalTest
