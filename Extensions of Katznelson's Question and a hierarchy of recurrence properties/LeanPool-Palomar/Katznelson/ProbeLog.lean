module
public import Katznelson.ProbeTape

/-! Encoding a walk with excessive drift as a forbidden trial, including the endpoint corrections and the accumulated approximation error. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s k W R L : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {c : I → ℝ} {a : I → Y} {u : Y → Grid q}

abbrev Log (q : Axis r m → ℕ) (d W k L : ℕ) (I Y : Type) :=
  Grid q × Y × Tape q d L I × (Fin k → Fin L) × (Fin k → Fin W → Symbol I)

def scenario (q : Axis r m → ℕ) [∀ i, NeZero (q i)] (s d W k L : ℕ) (a : I → Y)
    (g : Log q d W k L I Y) : Trial q Y k :=
  let z := g.2.2.1
  let j := g.2.2.2.1
  let b := g.2.2.2.2
  ⟨fun i => track s g.1 z (j i).val,
    fun i => g.2.1 + span (disp z (j i).val + read (b i)) a⟩

theorem logged (hc : ∀ i, |c i| ≤ 1) (hf : Free a (2*(L+W)))
    (hM : (4*m:ℕ)*(L*(4/(M:ℝ))) ≤ 1)
    {f : ℕ → Grid q × Y} {e : ℕ → ℝ}
    (h : Tolls.Travels (Road s d M W R u a c) f e L)
    (he : k * (2*(W:ℝ)+2) < Tolls.drift e L) :
    Bad (R+1) (scenario q s d W k L a) u := by
  obtain ⟨z,hz⟩ := describe h
  obtain ⟨j,hj,hsep⟩ := Tolls.spaced (fun i hi => bounded hc _ _ _ (h i hi)) he
  have hu (i : Fin k) := (hz _ (j i).isLt).2.2.2 (hj i)
  unfold Active at hu
  choose v hv hp using hu
  choose w hw using fun i => short_word (hv i)
  have ht (i : Fin k) := hz.trace _ (j i).isLt.le
  refine ⟨((f 0).1,(f 0).2,z,j,w),?_,?_⟩
  · apply separate hc hf (fun i => disp z (j i).val) (fun i => read (w i))
    · exact fun i => (ht i).2.2.2.trans (j i).isLt.le
    · intro i
      rw [hw]
      exact hv i
    intro i l hil
    rw [← (ht i).2.2.1,← (ht l).2.2.1]
    exact hsep _ _ hil
  intro i
  simp only [scenario,hw,span_add,← add_assoc,← (ht i).2.1]
  apply (ht i).1.mask _ (hp i)
  push_cast at hM ⊢
  rw [add_comm (R:ℝ)]
  apply add_le_add_left
  apply le_trans _ hM
  gcongr
  exact (j i).isLt.le

end Katznelson.Probes
end
