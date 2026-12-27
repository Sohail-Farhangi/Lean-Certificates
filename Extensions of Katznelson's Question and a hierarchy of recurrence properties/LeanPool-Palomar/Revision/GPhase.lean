module
public import Revision.GProduct

/-! Every centered phase vanishes modulo one in a filter in which every special nested test does. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


variable {L : Filter ℕ}

theorem centered (h : Zeros L) {p : Phase} (hp : Centered p) :
    Span L (fun n => p n) := by
  induction hp with
  | zero => exact .zero
  | var =>
    refine (Span.leaf (L := L) (.atom 1 1 one_pos)).agree (Eventually.of_forall fun n => ?_)
    simp [digit,SpecialGP.eval]
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg h
  | scale a _ hf => exact hf.scale a
  | round _ hf => exact (hf.approx h).nearest

theorem vanish (h : Zeros L) {p : Phase} (hp : Centered p) :
    Tendsto (fun n : ℕ => p n - rnd (p n)) L (𝓝 0) := by
  obtain ⟨z,_,hz⟩ := (centered h hp).approx h
  exact Tendsto.congr' (hz.pick.mono fun n he => by dsimp; rw [he]) hz

theorem phase (h : Zeros L) {P : ℤ → Prop} (hP : Near P) : ∀ᶠ n : ℕ in L, P n := by
  obtain ⟨S,hS,hc,δ,hδ,h₀⟩ := hP
  have hh : ∀ᶠ n : ℕ in L, ∀ p ∈ S, |p n - rnd (p n)| < δ := by
    rw [eventually_all_finite hS]
    intro p hp
    exact (vanish ‹Zeros L› (hc _ hp)).abs.eventually (gt_mem_nhds (by simpa using hδ))
  exact hh.mono (fun n hn => h₀ _ hn)

end Katznelson.Expressions
end
