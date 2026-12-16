module
public import Katznelson.SwitchBank

/-! All vertical conclusions at once, including a phase estimate whenever either endpoint can open the later gate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {p q : Fin B → ℕ} {U X : Type}
    {k : Ringlets q} {a : Tokens p q U} {b j : Fin B} {i : U} {v : Masks p q}

variable {G : X → X → Prop} {C : Bank X p} {t : ℕ} {ε η ν : ℝ}
    {h : Charges X p} [∀ j, NeZero (q j)]

theorem Ready.push (hr : Ready G a t ε η ν C) (hp : Pays G a C ν h)
    (he : 0 ≤ η) (hν : 2*π*ν ≤ η) {w : Fin B → ℕ}
    (hk : ∀ b, dist (rot (turn (k b))) (twist (w b) 1) ≤ η)
    (x : X) (v : Masks p q) (b : Fin B) (i : U) :
    Push b (w b) η (line C h x v) (line C h x (v + hop k a b i)) := by
  constructor
  · intro j
    by_cases hj : j = b
    · subst j
      simp only [scores,line,pushes]
      exact (hr b).step x _ i
    simp only [scores,line,keeps _ _ _ i hj,sub_self,abs_zero,he]
  · intro j hj
    simp [scores,line,keeps _ _ _ i hj]
  · exact fun _ hj => earlier h x v k a i hj
  · change dist (rot (phase h x _ b)) (twist (w b) 1 * rot (phase h x v b)) ≤ η
    rw [own]
    exact hk b
  intro j hj hv
  simp only [scores,line,pushes] at hv
  exact (later h x v k a i hj (hp.move b j x (v.1 b) i hv)).trans hν

end Katznelson.Switches
end
