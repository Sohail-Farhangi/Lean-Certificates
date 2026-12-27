module
public import Revision.GSpan

/-! A product of two rounded probes is a signed sum of three rounded approximants, eventually. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


variable {L : Filter ℕ} {f g : R}

theorem Approx.sub (hf : Approx L f) (hg : Approx L g) :
    Approx L (fun n => f n - g n) := by
  obtain ⟨a,ha,ha'⟩ := hf
  obtain ⟨b,hb,hb'⟩ := hg
  refine ⟨fun n => a n - b n,?_⟩
  simp only [Int.cast_sub]
  exact ⟨by simpa only [neg_one_mul,← sub_eq_add_neg] using ha.add (hb.scale (-1)),ha'.minus hb'⟩

theorem Approx.nearest (hf : Approx L f) : Span L (fun n => rnd (f n)) := by
  obtain ⟨a,ha,ha'⟩ := hf
  exact ha.agree (ha'.pick.mono fun _ h => by dsimp; rw [h])

theorem cancel (h : Zeros L) (P Q : SpecialGP)
    (h₁ : Approx L (fun n => P.eval n * digit Q n))
    (h₂ : Approx L (fun n => Q.eval n * digit P n))
    (h₃ : Approx L (fun n => P.eval n * Q.eval n)) :
    Span L (fun n => digit P n * digit Q n) := by
  let z (n : ℕ) : ℤ := round (P.eval n) * round (Q.eval n)
  have hh : Close L (fun n => P.eval n * digit Q n + Q.eval n * digit P n - P.eval n * Q.eval n)
      (fun n => z n) := by
    have hc := (Tendsto.mul (h P) (h Q)).neg
    rw [zero_mul,neg_zero] at hc
    exact hc.congr (fun n => by simp only [digit,z,Int.cast_mul]; ring)
  apply ((h₁.add h₂).sub h₃).nearest.agree
  filter_upwards [hh.pick] with n hn
  simp only [hn,z,Int.cast_mul]; rfl

end Katznelson.Expressions
end
