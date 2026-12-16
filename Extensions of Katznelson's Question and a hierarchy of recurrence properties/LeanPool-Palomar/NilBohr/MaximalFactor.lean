module

public import NilBohr.JointFactor

/-! # Maximal inverse limits from common refinements -/

@[expose] public section
namespace NilBohr.TestFactor
open ProLimits TopologicalSpace Set Function

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  {K : SystemClass} {T : X ≃ₜ X}

def Refines (C A : TestFactor K T) : Prop :=
  ∀ x y, C.p x = C.p y → A.p x = A.p y

theorem chain (D : TestFactor K T)
    (join : ∀ A B : TestFactor K T, ∃ C, Refines C A ∧ Refines C B) :
    ∃ A : ℕ → TestFactor K T, (∀ i, Refines (A (i+1)) (A i)) ∧
      ∀ x y, (∀ n, (A n).p x = (A n).p y) → Same K T x y := by
  obtain ⟨B,hB⟩ := sequence D
  choose j hj using join
  let A : ℕ → TestFactor K T := Nat.rec (B 0) (fun i a => j a (B (i+1)))
  refine ⟨A, fun i => (hj (A i) _).1, fun x y h => hB x y (fun i => ?_)⟩
  cases i with
  | zero => exact h 0
  | succ n => exact (hj (A n) _).2 x y (h (n+1))

omit [MetrizableSpace X] in
theorem tower (A : ℕ → TestFactor K T) (hA : ∀ i, Refines (A (i+1)) (A i)) :
    IsPro K (Image A) (action A) := by
  choose b hb using fun i => (A (i+1)).map.descend (A i).map (hA i)
  have hc (i : ℕ) (x : X) : b i ((A (i+1)).p x) = (A i).p x :=
    (congrFun (hb i).2 x).symm
  refine ⟨{
    stage := fun i => (A i).stage
    belongs := fun i => (A i).belongs
    bond := b
    bondCont := fun i => (hb i).1.cont
    bondOnto := fun i => (hb i).1.onto
    bondComm := fun i => (hb i).1.intertwine
    p := fun i z => z.val i
    cont := fun i => (continuous_apply i).comp continuous_subtype_val
    comm := fun _ _ => rfl
    compat := ?_
    separate := fun _ _ h => Subtype.ext (funext h)
    realize := ?_
  }⟩
  · intro i z
    obtain ⟨x,rfl⟩ := (projectMap A).onto z
    exact hc i x
  · intro z hz
    let F (i : ℕ) := {x : X | (A i).p x = z i}
    have cl (i) : IsClosed (F i) := isClosed_eq (A i).map.cont continuous_const
    have down (i) : F (i+1) ⊆ F i := by
      intro x hx
      exact (hc i x).symm.trans ((congrArg (b i) hx).trans (hz i))
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      F down (fun i => (A i).map.onto (z i)) (cl 0).isCompact cl
    exact ⟨project A x, mem_iInter.mp hx⟩

omit [MetrizableSpace X] in
theorem universal (A : ℕ → TestFactor K T)
    (hA : ∀ x y, (∀ n, (A n).p x = (A n).p y) → Same K T x y)
    (hpro : IsPro K (Image A) (action A)) :
    MaximalProFactor K T (action A) (project A) := by
  refine ⟨projectMap A, hpro, ?_⟩
  intro Z _ _ _ Q f hf hZ
  obtain ⟨P⟩ := hZ
  apply (projectMap A).descend hf
  intro x y hxy
  have hs : Same K T x y := hA x y (fun i => congrFun (congrArg Subtype.val hxy) i)
  apply P.separate
  intro i
  exact hs {
    stage := P.stage i
    belongs := P.belongs i
    p := P.p i ∘ f
    map := ⟨(P.cont i).comp hf.cont, (P.onto i).comp hf.onto,
      fun x => (congrArg (P.p i) (hf.intertwine x)).trans (P.comm i (f x))⟩ }

/-- Only a single stage and pairwise common refinements are needed.
No closure under infinite products is assumed. -/
theorem maximal_of_refinements
    (h : ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
      [Nonempty Y] (R : Y ≃ₜ Y), ForwardMinimal R →
      Nonempty (TestFactor K R) ∧
      ∀ A B : TestFactor K R, ∃ C, Refines C A ∧ Refines C B) :
    HasMaximalFactors K := by
  intro Y _ _ _ _ R hm
  obtain ⟨⟨D⟩,hj⟩ := h Y R hm
  obtain ⟨A,hA,hs⟩ := chain D hj
  exact ⟨Image A, inferInstance, inferInstance, inferInstance, action A, project A,
    universal A hs (tower A hA)⟩

end NilBohr.TestFactor
