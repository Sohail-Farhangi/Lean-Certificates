module

public import PCoeff.IslandPull
public import PCoeff.RearPast

/-! # All bilateral limits of a screened insertion have free coordinates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

open PMix.Fixed PMix.Fixed.Beds PMix.Fixed.Radial
variable {π : Equiv.Perm (Fin (n+2))} (C : Channeled π) (O : Origin C.row)
  {a p u : ℝ} {ι : Type} [Fintype ι]

open PMix.Fixed.Tape
namespace Rear
variable (B : Fixed.Absolute.Frame C.row) (Y : ℤ → Parcel C)


variable {Q P : ℕ → ℕ} {K : ℕ}

omit [Fintype ι] in
theorem independent [NeZero B.dim] (T : Islands.Layout Q P K) (hy : lawful C B Y)
    {f : ι → Parcel C} {ω : ℕ → ι} {c : ℝ}
    (hc : 0 < c) (hv : Avoids (fun _ n w ↦ signFailure (act C B ∘ f) c n w) ω) :
    Unrelated C (Islands.insertAt Y Q P (f ∘ ω)) := by
  intro v Z h
  obtain ⟨t,ht⟩ := Islands.dichotomy T h.1
  apply of_certified C B Z (i:=t)
  rcases ht with hf|hi
  · exact of_free C B Z hc hv (Islands.pullFree Y h hf)
  exact of_clips C B Z hy (Islands.pullY Y T h hi)

end Rear

end PMix.Lineage
