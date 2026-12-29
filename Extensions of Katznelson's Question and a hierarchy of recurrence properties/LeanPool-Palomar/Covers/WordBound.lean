module
public import Covers.UpperWord

/-! Finite words: a uniform comparison at every rank, for both signs and every integer origin. -/
@[expose] public section
noncomputable section
namespace Katznelson.FourCopies

namespace Walk
variable {P : Radices} (w : Walk P)

/-- The coefficient above each rank is independent of n. The congruence
for high labels holds modulo Q itself, hence modulo every divisor of Q.
The matched quotient labels differ by exactly b, not just modulo one mask. -/
theorem all_ranks (t : ℕ) : ∀ i < t, ∃ b : ℤ, 2 ∣ b ∧
    w.lower t = w.lower i + P.place i *
      (w.a i + P.v i * (w.e i + P.Q i * (P.F i * b))) ∧
    ∀ n : ℤ, let z := n / P.place i
             let z' := (n + w.lower t) / P.place i
             dist (phase (P.m i) (lo (P.v i) z'))
               (phase (P.m i) (lo (P.v i) z) + phase (P.m i) (w.a i)) ≤ 1/(P.m i:ℝ) ∧
             (∃ j : ℤ, |j| ≤ 1 ∧ P.F i ∣ slot (P.v i) (P.Q i) (P.F i) z' -
               (slot (P.v i) (P.Q i) (P.F i) z + j)) ∧
             ∀ u v, Matched (P.ramp i) (P.v i) (P.Q i) z z' (w.e i) b u v := by
  intro i hi
  obtain ⟨b,hb,h⟩ := w.cut hi
  have hv := P.hv i
  have hp : 0 ≤ P.ε i := le_trans (by positivity) (w.budget i)
  exact ⟨b,hb,h,fun n => lemma25_1 (n:=n) (P.ramp i) hp (P.pos i) hv
    (P.hQ i) (P.hF i) (P.hm i) (P.hd i) (w.low i) (w.high i) (w.limited i)
    (w.evenHigh i) hb (P.parity i) (w.budget i) (congrArg (n + ·) h)⟩

end Walk

end Katznelson.FourCopies
end
