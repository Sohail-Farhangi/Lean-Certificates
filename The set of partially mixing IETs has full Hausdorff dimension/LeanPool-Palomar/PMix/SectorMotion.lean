module

public import PMix.SectorWord

/-! # The chart graph theorem with only the two invariances -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
variable {X : Type*}

structure Motion (X : Type*) where
  move : ℝ → Equiv.Perm X
  zero : ∀ x, move 0 x = x
  add : ∀ a b x, move (a+b) x = move b (move a x)

namespace Motion
variable (H V : Motion X) (K : Subfield ℝ)

def motions : K ⊕ K → Equiv.Perm X :=
  Sum.elim (fun a ↦ H.move a.val) (fun b ↦ V.move b.val)

theorem neg (a : ℝ) (x : X) : H.move (-a) x = (H.move a).symm x := by
  apply (H.move a).injective
  rw [← H.add,neg_add_cancel,H.zero,Equiv.apply_symm_apply]

def horizontal : Axis K (run (motions H V K)) where
  shift a := H.move a.val
  zero := H.zero
  add _ _ := H.add _ _
  act a :=
    ⟨fun _ _ ↦ ⟨[.inl a],rfl,rfl⟩,
      fun _ _ ↦ ⟨[.inl (-a)],H.neg _ _,H.neg _ _⟩⟩

def vertical : Axis K (run (motions H V K)) where
  shift b := V.move b.val
  zero := V.zero
  add _ _ := V.add _ _
  act b :=
    ⟨fun _ _ ↦ ⟨[.inr b],rfl,rfl⟩,
      fun _ _ ↦ ⟨[.inr (-b)],V.neg _ _,V.neg _ _⟩⟩

variable [MeasurableSpace X] [MeasurableEq X] {K : Subfield ℝ} [Countable K]
    {n : ℕ} [NeZero n] {e : K} {B : Board e n}

theorem graph_law (C : Chart B (horizontal H V K) (vertical H V K))
    {ν : Measure (X × X)} [IsFiniteMeasure ν]
    (hm : ∀ a, Measurable (H.move a)) (vm : ∀ b, Measurable (V.move b))
    (hp : ∀ a, MeasurePreserving (Prod.map (H.move a) (H.move a)) ν ν)
    (vp : ∀ b, MeasurePreserving (Prod.map (V.move b) (V.move b)) ν ν)
    {F : ℕ → X → X} (hf : ∀ n, Measurable (F n))
    (hc : ∀ᵐ p ∂ν, ∃ n, p.2 = F n p.1)
    (hi : ∀ᵐ p ∂ν, C.Interior p.2) :
    ∀ᵐ p ∂ν, p.1 = p.2 :=
  C.graphs_diagonal (run_moves _)
    (run_measurable (by rintro (a|b); exact hm a.val; exact vm b.val))
    (run_preserving (by rintro (a|b); exact hp a.val; exact vp b.val)) hf hc hi

end Motion
end PMix.Sectors
