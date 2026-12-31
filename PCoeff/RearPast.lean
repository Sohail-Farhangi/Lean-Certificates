module

public import PCoeff.RearCert
public import PCoeff.GroupingSignFamily

/-! # Certifying a limiting past by free words -/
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


def containsPast (i : ℤ) (f : ι → Parcel C) (ω : ℕ → ι) :=
  ∀ m : ℕ, ∃ b, past C Y (i-m) m = (Window.segment ω b m).map f

omit [Fintype ι] in
theorem of_free {i : ℤ} {f : ι → Parcel C} {ω : ℕ → ι} {c : ℝ}
    (hc : 0 < c) (hv : Avoids (fun _ n w ↦ signFailure (act C B ∘ f) c n w) ω)
    (h : containsPast C Y i f ω) : certified C B Y i := by
  intro v hg hn
  obtain ⟨m,hm,ht⟩ := (hv.and ((cutoff_top hc).eventually (eventually_ge_atTop ‖v‖))).exists
  obtain ⟨b,hb⟩ := h m
  refine ⟨m,?_⟩
  rw [hb,multiply,List.map_map]
  exact Classical.byContradiction fun he ↦ hm b ⟨v,hg,hn,ht,he⟩

def clips (i : ℤ) (Z : ℤ → Parcel C) :=
  ∀ m : ℕ, ∃ j : ℤ, past C Y (i-m) m = past C Z (j-m) m

def lawful (Z : ℤ → Parcel C) :=
  ∀ v : Row B.dim, Grid v → v ≠ 0 → ∃ m : ℕ, ∀ i : ℤ,
    Signed (multiply (act C B) (past C Z (i-m) m) *ᵥ v)

theorem of_clips {i : ℤ} {Z : ℤ → Parcel C} (hz : lawful C B Z)
    (h : clips C Y i Z) : certified C B Y i := by
  intro v hg hn
  obtain ⟨m,hm⟩ := hz v hg hn
  obtain ⟨j,hj⟩ := h m
  exact ⟨m,by rw [hj]; exact hm j⟩

end Rear

end PMix.Lineage
