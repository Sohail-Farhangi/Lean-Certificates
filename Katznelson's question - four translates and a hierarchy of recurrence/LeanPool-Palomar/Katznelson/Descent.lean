module
public import Katznelson.Chart

/-! Cyclic descent. This supplies the obstruction directly, without a topological equivariant mapping theorem. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p r : ℕ} [NeZero p] {A : Cyclic X p} {B : ℕ → List X → Prop}

namespace Chart
variable (C : Chart A B r)

theorem descend [Nontrivial (ZMod p)] (L : Filtration A B) (i : ℕ) (hi : i < r)
    (g : Co X p) (hg : ∀ l, B (i+1) l → l.length = i+2 → bd g l = 0)
    (ha : ∀ l, B i l → l.length = i+1 → A.op i (C.F i) l = A.op i g l) : False := by
  induction i generalizing g with
  | zero =>
    obtain ⟨v,hv⟩ := (L.contract 0).exact (n:=1) g hg
    obtain ⟨x,hx⟩ := L.base
    have h := ha _ hx rfl
    rw [C.bottom (L.inc (Nat.zero_le _) hx) (by simp),
      A.op_congr (g:=bd v) _ (fun t => by
        simpa [pull] using hv _ (L.inv hx t) (by simp)),
      ← A.bd_op,bd_cons,bd_nil,sub_zero] at h
    exact one_ne_zero (h.trans (A.N_nil _))
  | succ i ih =>
    obtain ⟨v,hv⟩ := (L.contract (i+1)).exact (n:=i+2) g hg
    apply ih (by omega) (C.F i - A.op (i+1) v)
    · intro l hl e
      rw [bd_sub,Pi.sub_apply,← C.relate L _ (L.inc hi.le hl) e,ha _ hl e,
        A.op_congr (g:=bd v) _ (fun t => by
          simpa [pull] using hv _ (L.inv hl t) (by simp [e])),A.bd_op,sub_self]
    intro l _ _
    rw [A.op_sub,A.op_op,sub_zero]

theorem impossible [Nontrivial (ZMod p)] (L : Filtration A B) (hr : 0 < r)
    (c : Chart A B r) : False := by
  apply c.descend L (r-1) (by omega) (c.F (r-1)) _ (fun _ _ _ => rfl)
  intro l hl len
  have h := L.inc (show r-1+1 ≤ r by omega) hl
  exact c.vanish L _ h len (by have := (c.bound h (by omega)).2; omega)

end Chart

end Katznelson.Hamming
end
