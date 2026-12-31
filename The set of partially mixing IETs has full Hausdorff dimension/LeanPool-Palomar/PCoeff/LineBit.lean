module

public import PCoeff.LineLeg

/-! # Right endpoints of each itinerary intersected with one tested flag -/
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


def beginAt (p : Rows (Fin k)) (L : List (Fin k)) (i : Fin k) (w : List (Fin k))
    (x : Fin k → ℝ) :=
  max (position L x i) (lower p w x + max (offset p w x) 0)

def endAt (p : Rows (Fin k)) (L : List (Fin k)) (i : Fin k) (w : List (Fin k))
    (x : Fin k → ℝ) :=
  min (position L x i + x i) (upper p w x + max (offset p w x) 0)

def bit (p : Rows (Fin k)) (L : List (Fin k)) (i : Fin k) (w : List (Fin k))
    (x : Fin k → ℝ) :=
  Set.Ico (beginAt p L i w x) (endAt p L i w x)

def gain (p : Rows (Fin k)) (L : List (Fin k)) (i : Fin k) (w : List (Fin k))
    (x : Fin k → ℝ) :=
  max (endAt p L i w x - beginAt p L i w x) 0

theorem bit_size (p : Rows (Fin k)) (L : List (Fin k)) (i : Fin k)
    (w : List (Fin k)) (x : Fin k → ℝ) :
    volume.real (bit p L i w x) = gain p L i w x := by
  rw [bit,measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal']
  rfl

theorem in_bit (hp : p.Valid) (hx : ∀ i, 0 < x i) (he : s = offset p w x) :
    t ∈ bit p L i w x ↔ t ∈ piece L x i ∧ first s t ∈ base x ∧ last s t ∈ base x ∧
      follows p x w (first s t) (last s t) := by
  have hu : t ∈ bit p L i w x ↔ t ∈ piece L x i ∧
      first s t ∈ Set.Ico (lower p w x) (upper p w x) := by
    simp only [bit,beginAt,endAt,Set.mem_Ico,max_le_iff,lt_min_iff,first,he,piece,
      le_sub_iff_add_le,sub_lt_iff_lt_add]
    tauto
  rw [hu,path hp hx]
  refine and_congr_right fun _ ↦ ⟨?_,fun h ↦ ⟨_,h.2⟩⟩
  rintro ⟨b,hb,hf⟩
  have hb' : b = last s t := by rw [endpoint hp hx hf,diff,he]; rfl
  subst b
  refine ⟨?_,hb,hf⟩
  cases w with
  | nil => rw [follows] at hf; exact hf.symm ▸ hb
  | cons j w =>
    rw [follows] at hf
    exact piece_subset_base hp.1 (fun i ↦ (hp.2.2 i).1) hx j hf.1

end Pencil

end PMix.Fixed
