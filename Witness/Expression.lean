module
public import Witness.BlockPolynomial
public import Witness.Round
/-! Successive thinning for centered expressions. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter Finset

abbrev Inputs := MapB (Far ℤ)
abbrev Vector := ℕ → Phase
def eval (f : Vector) (x : Inputs) (D : Block) : Far ℝ :=
  Germ.map₂ (fun (j : ℕ) (t : ℤ) => f j t) (Germ.ofFun id) (x D)
def ints : Vector := fun _ t => t

inductive LiftCentered : Vector → Prop
  | zero : LiftCentered (fun _ _ => 0)
  | var : LiftCentered ints
  | add {p q} : LiftCentered p → LiftCentered q → LiftCentered (fun i t => p i t + q i t)
  | mul {p q} : LiftCentered p → LiftCentered q → LiftCentered (fun i t => p i t * q i t)
  | scale (a : ℕ → ℝ) {p} : LiftCentered p → LiftCentered (fun i t => a i * p i t)
  | round {p} : LiftCentered p → LiftCentered (fun i t => rnd (p i t))
def onBlocks (x : Inputs) (b : Blocks) : Inputs := fun E => x (b E)
def Regular (x : Inputs) := Poly (eval ints x)
theorem Regular.cut {x : Inputs} (h : Regular x) (b : Blocks) : Regular (onBlocks x b) :=
  Poly.restrict h b

variable {L : Type} [AddCommGroup L] {g : Gauge L} {l : ℕ → L}
def Tame (g : Gauge L) (f : Vector) : Prop :=
  ∀ (l : ℕ → L), Rich g l → ∀ x : Inputs, Regular x →
    ∃ b : Blocks, Rich g (regroup b l) ∧ Poly (eval f (onBlocks x b))

theorem Tame.two {p q : Vector} (h : Tame g p) (k : Tame g q) (hl : Rich g l)
    {x : Inputs} (hx : Regular x) :
    ∃ b : Blocks, Rich g (regroup b l) ∧ Poly (eval p (onBlocks x b)) ∧
      Poly (eval q (onBlocks x b)) := by
  obtain ⟨b,hb,hp⟩ := h l hl x hx
  obtain ⟨c,hc,hq⟩ := k _ hb _ (hx.cut b)
  exact ⟨b.comp c,hc.comp,hp.restrict c,hq⟩

theorem LiftCentered.tame {f : Vector} (hf : LiftCentered f) (graphs : Graphs g) : Tame g f := by
  induction hf with
  | zero =>
    intro l h x _
    refine ⟨Blocks.id,by simpa,?_⟩
    have e : eval (fun _ _ => 0) (onBlocks x Blocks.id) = fun _ => 0 := by
      funext E
      unfold eval
      induction (onBlocks x Blocks.id E) using Germ.inductionOn with
      | h f => rfl
    rw [e]
    exact Poly.zero
  | var =>
    intro l h x hx
    exact ⟨Blocks.id,by simpa,hx⟩
  | @add p q _ _ ih jh =>
    intro l h x hx
    obtain ⟨b,hb,hp,hq⟩ := ih.two jh h hx
    refine ⟨b,hb,?_⟩
    convert hp.add hq using 1
    funext E
    unfold eval
    induction (onBlocks x b E) using Germ.inductionOn with
    | h f => rfl
  | @mul p q _ _ ih jh =>
    intro l h x hx
    obtain ⟨b,hb,hp,hq⟩ := ih.two jh h hx
    refine ⟨b,hb,?_⟩
    convert hp.mul hq using 1
    funext E
    unfold eval
    induction (onBlocks x b E) using Germ.inductionOn with
    | h f => rfl
  | scale a _ ih =>
    intro l h x hx
    obtain ⟨b,hb,hp⟩ := ih l h x hx
    refine ⟨b,hb,?_⟩
    convert hp.scale (Germ.ofFun a) using 1
    funext E
    unfold eval
    induction (onBlocks x b E) using Germ.inductionOn with
    | h f => rfl
  | @round p _ ih =>
    intro l h x hx
    obtain ⟨b,hb,hp⟩ := ih l h x hx
    obtain ⟨d,hd⟩ := hp.2
    let q := eval p (onBlocks x b)
    obtain ⟨c,hc,hq⟩ := phase_thin graphs hb (Set.finite_singleton q)
      (by simpa using hp) (show (0 : ℝ) < 1/2^(d+1) by positivity)
    refine ⟨b.comp c,hc.comp,?_⟩
    have hr : Poly (fun E => farRound (q (c E))) :=
      ⟨by simp [c.empty,show q ∅ = 0 from hp.1,farRound_zero],d,
        (hd.restrict c).round (hq q rfl)⟩
    convert hr using 1
    funext E
    unfold q eval onBlocks
    change Germ.map₂ (fun (j : ℕ) (t : ℤ) => (rnd (p j t) : ℝ)) (Germ.ofFun id)
      (x (b (c E))) = farRound (Germ.map₂ (fun (j : ℕ) (t : ℤ) => p j t) (Germ.ofFun id)
      (x (b (c E))))
    induction (x (b (c E))) using Germ.inductionOn with
    | h f => rfl
end Witness
