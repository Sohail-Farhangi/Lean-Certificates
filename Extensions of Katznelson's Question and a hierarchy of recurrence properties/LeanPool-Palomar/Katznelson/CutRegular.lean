module
public import Katznelson.CutLens

/-! Both implications of Lemma 17.1 survive on the same minimal system. No claim about an invariant law is required for these conclusions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {V : ℕ → ℕ}
abbrev Model (u : ℕ → Stream V) := Core (move V) u

def Core.eye {u : ℕ → Stream V} (C : Model u) :=
  lens (fun x : C.space => paint x.val) (paint_cont.comp continuous_subtype_val)

def Success (p q : Paint) (a : Bool) : Prop :=
  p.1 = q.1 → q.2 - p.2 = Reading.unit a

def Regular (D : Archive) (u : ℕ → Stream V) :=
  (∀ r ∈ D.records, ∀ᶠ n in atTop, ∀ t, Success (u n t).1 (u n (t+r.d)).1 r.bit) ∧
  (∀ d ∈ D.forbidden, ∀ᶠ n in atTop, ∀ t, (u n (t+d)).1 ≠ (u n t).1)

theorem end_pair {u : ℕ → Stream V} (C : Model u) (s : ℤ)
    (q : Paint → Paint → Prop)
    (h : ∀ᶠ n in atTop, ∀ t, q (u n t).1 (u n (t+s)).1) (x : C.space) :
    q (paint x.val) (paint (C.act s x).val) := by
  let f (y : Stream V) := (paint y,paint (move V s y))
  have hc : Continuous f := paint_cont.prodMk (paint_cont.comp ((move V).cont _))
  apply C.pass (A:=f ⁻¹' {p | q p.1 p.2}) ((isClosed_discrete _).preimage hc) _ x
  filter_upwards [h] with n hn
  intro t
  change q (u n (0+t)).1 (u n (0+s+t)).1
  simpa [add_comm s t] using hn t

theorem regular {u : ℕ → Stream V} (C : Model u) {D : Archive} (h : Regular D u) :
    C.eye.Rule D C.act ∧
    ∃ U : Set C.space, IsClopen U ∧ U.Nonempty ∧ ¬ C.act.Returns D.forbidden U := by
  constructor
  · intro r hr x he
    have ha := end_pair C r.d (fun x y => Success x y r.bit) (h.1 r hr) x
    exact ha (idx_inj he)
  apply cylinder C.act (f:=fun x => paint x.val) (paint_cont.comp continuous_subtype_val)
  intro n hn x
  exact end_pair C n (fun p q => q ≠ p) (h.2 n hn) x

theorem no_zero {u : ℕ → Stream V} {D : Archive} (h : Regular D u) : 0 ∉ D.forbidden := by
  intro he
  obtain ⟨n,hn⟩ := (h.2 0 he).exists
  simpa using hn 0

end Katznelson.Limit
end
