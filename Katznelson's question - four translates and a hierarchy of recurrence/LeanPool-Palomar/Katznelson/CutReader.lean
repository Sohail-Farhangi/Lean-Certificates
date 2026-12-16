module
public import Katznelson.CutRegular

/-! The common lag and the cut condition are read through finite, discrete observations. In particular the signed-coordinate tie rule causes no continuity assumption. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {V : ℕ → ℕ} {u : ℕ → Stream V} {D : Archive} {L : ℕ → ℕ}

structure Schedule (D : Archive) (L : ℕ → ℕ) {V : ℕ → ℕ} (u : ℕ → Stream V) where
  M : ℕ → ℕ
  lo : ℕ → ℤ
  hi : ℕ → ℤ
  rare : Tendsto (fun i => (M i : ℝ≥0∞) / V i) atTop (𝓝 0)
  inspect : ∀ i, ∀ᶠ n in atTop, ∀ t : ℤ,
    let x := move V t (u n)
    let w := digit i x
    let y := move V (L i) x
    w + M i < V i → Carry.lowTag (V i) (lo i) (hi i) (w + M i) =
      Carry.lowTag (V i) (lo i) (hi i) w →
    (paint x).1 = (paint y).1 ∧ (paint y).2 - (paint x).2 = Reading.unit (answer i x (D.question i))

def Schedule.reader (H : Schedule D L u) (C : Model u) : Reader C.eye C.act D L where
  b i x := answer i x.val
  w i x := digit i x.val
  V := V
  M := H.M
  lo := H.lo
  hi := H.hi
  rare := H.rare
  lt i x := Int.ofNat_lt.mpr ((x.val 0).2.2 i).isLt
  read := by
    intro i x h1 h2
    let f (w : Stream V) := (digit i w,answer i w (D.question i),paint w,paint (move V (L i) w))
    have hc : Continuous f := (digit_cont _).prodMk
      (((continuous_apply _).comp (answer_cont i)).prodMk
       (paint_cont.prodMk (paint_cont.comp ((move V).cont _))))
    let A : Set (ℤ × Bool × Paint × Paint) := {z | z.1 + H.M i < V i →
      Carry.lowTag (V i) (H.lo i) (H.hi i) (z.1 + H.M i) =
        Carry.lowTag (V i) (H.lo i) (H.hi i) z.1 →
      z.2.2.1.1 = z.2.2.2.1 ∧ z.2.2.2.2 - z.2.2.1.2 = Reading.unit z.2.1}
    have ht := C.pass (A:=f ⁻¹' A) ((isClosed_discrete A).preimage hc) (H.inspect i) x
    obtain ⟨a,b⟩ := ht h1 h2
    exact ⟨congrArg idx a,b⟩

end Katznelson.Limit
end
