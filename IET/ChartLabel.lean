module
public import IET.ChartRun
public import IET.ChartUniform
public import IET.LocalErgodic
public import Mathlib.Data.Set.Finite.List
public import IET.LocalSpace

/-! # Keeping finite Rauzy instructions in the limit -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical
open Compress Step
variable {T : ℝ → ℝ} {ι : Type} [Fintype ι]
    {L P : Layout ι} {C : Base} {r : ι → ℝ}

open IET.Boundary Mixing
variable {σ : Measure Frequency} {m c : ℝ}

theorem Elementary.unimodular [DecidableEq ι] {I : Induction L P C} (h : Elementary I) :
    Clock.Unimodular I.word := by
  cases h with
  | @top a b left ht hx hy =>
    apply Clock.elementary_unimodular b a (fun e => ht.ne (congrArg _ e))
    · intro i hi
      simp [top_step,words,hi]
    exact Or.inl (by simp [top_step,words])
  | @bot a b left ht hx hy =>
    apply Clock.elementary_unimodular b a (fun e => ht.ne (congrArg _ e))
    · intro i hi
      simp [bot_step,words,hi]
    exact Or.inr (by simp [bot_step,words])

theorem Moves.unimodular [DecidableEq ι] {I : Induction L P C} {n : ℕ} (h : Moves I n) :
    Clock.Unimodular I.word := by
  induction h with
  | nil => exact Clock.relabel_unimodular (Equiv.refl _)
  | step _ he ih => exact ih.comp he.unimodular

structure Label (ι : Type) (N : ℕ) where
  letter : ι
  steps : List (Op ι)
  bound : steps.length ≤ N

instance {N : ℕ} : Finite (Label ι N) := by
  have : Finite {l : List (Op ι) // l.length ≤ N} := List.finite_length_le _ _
  apply Finite.of_injective (fun p : Label ι N =>
    (p.letter,(⟨p.steps,p.bound⟩ : {l : List (Op ι) // l.length ≤ N})))
  rintro ⟨a,l,h⟩ ⟨b,w,k⟩ he
  simp only [Prod.mk.injEq,Subtype.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  rfl

variable {N : ℕ}
instance : TopologicalSpace (Label ι N) := ⊥
instance : DiscreteTopology (Label ι N) := ⟨rfl⟩
instance : MeasurableSpace (Label ι N) := borel _
instance : BorelSpace (Label ι N) := ⟨rfl⟩


def Label.D (e : Label ι N) : (ι → ℤ) ≃+ (ι → ℤ) :=
  if h : Clock.Unimodular (Output.letters e.steps) then h.choose else AddEquiv.refl _

theorem Label.D_spec (e : Label ι N) {A : Output L} (he : Output.Runs L e.steps A) :
    ∀ i, e.D (Clock.letter i) = Prefix.gain Clock.letter (A.I.word i) := by
  have hm : Clock.Unimodular (Output.letters e.steps) := he.word ▸ he.moves.unimodular
  rw [Label.D, dite_eq_left hm,he.word]
  exact hm.choose_spec

def Label.transport (e : Label ι N) (ν : ProbabilityMeasure (Phase (ι → ℤ))) :=
  ν.map (Clock.pull e.D.toAddMonoidHom)

omit [Fintype ι] in
theorem Label.continuous (e : Label ι N) : Continuous e.transport :=
  ProbabilityMeasure.continuous_map (Clock.pull e.D.toAddMonoidHom).continuous

end
end IET.Chart
