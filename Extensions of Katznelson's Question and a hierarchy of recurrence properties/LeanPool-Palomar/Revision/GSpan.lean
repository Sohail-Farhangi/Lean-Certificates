module
public import Revision.GApprox

/-! Germs spanned by rounded special polynomials; closure under adjoining a monomial and rounding. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


def digit (P : SpecialGP) : R := fun n => round (P.eval n)

inductive Span (L : Filter ℕ) : R → Prop where
  | zero : Span L (fun _ => 0)
  | leaf (P : SpecialGP) : Span L (digit P)
  | add {f g} : Span L f → Span L g → Span L (fun n => f n + g n)
  | scale (a : ℝ) {f} : Span L f → Span L (fun n => a*f n)
  | agree {f g} : Span L f → f =ᶠ[L] g → Span L g

def Approx (L : Filter ℕ) (f : R) : Prop :=
  ∃ z : ℕ → ℤ, Span L (fun n => z n) ∧ Close L f (fun n => z n)

variable {L : Filter ℕ} {f g : R}

theorem Approx.add (hf : Approx L f) (hg : Approx L g) :
    Approx L (fun n => f n + g n) := by
  obtain ⟨a,ha,ha'⟩ := hf
  obtain ⟨b,hb,hb'⟩ := hg
  refine ⟨fun n => a n + b n,?_⟩
  simp only [Int.cast_add]
  exact ⟨ha.add hb,ha'.plus hb'⟩

theorem Approx.change (hf : Approx L f) (h : g =ᶠ[L] f) : Approx L g := by
  obtain ⟨z,hz,he⟩ := hf
  exact ⟨z,hz,he.change h .rfl⟩

theorem Zeros.wrap (h : Zeros L) (P : SpecialGP) (a : ℝ) (d : ℕ) :
    Approx L (fun n => a * (n:ℝ)^d * digit P n) := by
  cases d with
  | zero =>
    refine ⟨_,.leaf (P.scale a),?_⟩
    simp only [digit,pow_zero,mul_one,SpecialGP.eval_scale]
    have he := (h (P.scale a))
    simp only [SpecialGP.eval_scale] at he
    have ha := (h P).scale a
    exact (Close.next (by
      unfold Close
      simpa only [neg_sub,neg_zero] using (show Tendsto _ _ _ from ha).neg) he)
  | succ d =>
    let A := SpecialGP.nest a (d+1) (by omega) P
    exact ⟨_,.leaf A,h A⟩

theorem Span.wrap (hf : Span L f) (h : Zeros L) (a : ℝ) (d : ℕ) :
    Approx L (fun n => a * (n:ℝ)^d * f n) := by
  induction hf generalizing a with
  | zero =>
    simp only [mul_zero]
    exact ⟨fun _ => 0,by simp only [Int.cast_zero]; exact .zero,
      by simp only [Int.cast_zero]; exact Close.same _⟩
  | leaf P => exact h.wrap P a d
  | add _ _ ih jh =>
    simp only [mul_add]
    exact (ih a).add (jh a)
  | scale c _ ih =>
    apply (ih (a*c)).change
    exact Eventually.of_forall fun n => by ring
  | agree _ he ih => exact (ih a).change (he.symm.mono fun _ hh => by dsimp; rw [hh])

end Katznelson.Expressions
end
