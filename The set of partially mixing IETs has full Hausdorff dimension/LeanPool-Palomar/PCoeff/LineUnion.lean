module

public import PCoeff.LineBit

/-! # A marked class gives disjoint itinerary intervals in each flag -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pencil
open PMix.Rauzy Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {i j : Fin k}
  {x y z v : Fin k → ℝ} {s t : ℝ} {L u w : List (Fin k)}
  {a b : Fin k → ℤ} {F G : (Fin k → ℝ) → ℝ}

open PMix.Fixed.Clock.Score
variable {D : Finset (List (Fin k))}


theorem off_eq (hp : p.Valid) (hw : w ∈ eligible p v) (x : Fin k → ℝ) :
    p.jump x ⬝ᵥ v = offset p w x := (jump_eq hp hw.2 x).symm

theorem disjoint_words (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hu : u ∈ eligible p v) (hw : w ∈ eligible p v)
    (ht : t ∈ bit p L i u x) (ht' : t ∈ bit p L i w x) : u = w := by
  have h₁ := ((in_bit hp.1 hx (off_eq hp.1 hu x)).mp ht).2.2.2
  have h₂ := ((in_bit hp.1 hx (off_eq hp.1 hw x)).mp ht').2.2.2
  obtain ⟨q,hq,ha,_,⟨l,hl⟩,_⟩ := get_absolute hp
  refine follows_same_time hp.1 hx h₁ h₂ (ha.exact_time hl hq ?_)
  unfold same
  rw [show vector u - vector w = (vector u - v) - (vector w - v) by abel]
  change row p _ = _
  rw [map_sub]
  change height p _ - height p _ = _
  rw [hu.2,hw.2,sub_self]

theorem total_gain (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hd : ∀ w, w ∈ D ↔ w ∈ eligible p v) (L : List (Fin k)) (i : Fin k) :
    share (good p x v (p.jump x ⬝ᵥ v)) (piece L x i) =
      ∑ w ∈ D, gain p L i w x := by
  have he : good p x v (p.jump x ⬝ᵥ v) ∩ piece L x i = ⋃ w ∈ D, bit p L i w x := by
    ext t
    constructor
    · rintro ⟨⟨ha,hb,w,hw,hf,hv⟩,hi⟩
      have hh : w ∈ eligible p v := ⟨hw,hv⟩
      exact Set.mem_iUnion₂.mpr ⟨w,(hd _).mpr hh,
        (in_bit hp.1 hx (off_eq hp.1 hh x)).mpr ⟨hi,ha,hb,hf⟩⟩
    intro ht
    obtain ⟨w,hw,hi⟩ := Set.mem_iUnion₂.mp ht
    have hh := (hd _).mp hw
    obtain ⟨hi,ha,hb,hf⟩ := (in_bit hp.1 hx (off_eq hp.1 hh x)).mp hi
    exact ⟨⟨ha,hb,w,hh.1,hf,hh.2⟩,hi⟩
  have hm : ∀ w ∈ D, MeasurableSet (bit p L i w x) := fun _ _ ↦ measurableSet_Ico
  rw [share,he,measureReal_biUnion_finset _ hm (fun w _ ↦ by simp [bit])]
  · exact sum_congr rfl fun w _ ↦ bit_size p L i w x
  intro u hu w hw hne
  exact Set.disjoint_left.mpr fun _ h h' ↦
    hne (disjoint_words hp hx ((hd _).mp hu) ((hd _).mp hw) h h')

end Pencil

end PMix.Fixed
