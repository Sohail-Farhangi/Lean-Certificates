module
public import Covers.Threshold
public import Katznelson.Coding
public import Katznelson.ReadFactor

/-! Clopen coding preserves both the eleven consecutive visits and nonrecurrence. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

def U := {z | 0 < B.gap z}
theorem window_open : IsOpen B.U := isOpen_lt continuous_const B.gap_cont
abbrev Film := Coding B.time B.U

theorem exposed : Nonempty B.Film := Coding.exists_code _ _

abbrev ElevenHits (Y : Binary) := ∀ x : Y.states, ∃ j : Fin 11, Y.act j.val x ∈ Y.one

theorem eleven (C : B.Film) : ElevenHits C.model := by
  rintro ⟨_,z,hz,rfl⟩
  obtain ⟨i,hi⟩ := B.within z.1
  refine ⟨i,?_⟩
  change z.2 (0 + (i.val:ℤ)) = true
  rw [zero_add]
  exact hull_true (C.sub hz) B.window_open hi

theorem misses : ¬ B.time.Returns B.R B.U := by
  rintro ⟨_,⟨a,d,h,rfl⟩,_,z,hz,hz'⟩
  change 0 < B.gap z at hz
  let n := B.labels.num a - B.labels.num d
  have he : ((n.natAbs:ℕ):ℤ) = n ∨ ((n.natAbs:ℕ):ℤ) = -n := by omega
  change 0 < B.gap (B.time (n.natAbs:ℤ) z) at hz'
  rcases he with e|e
  · rw [e] at hz'
    exact (B.no_both h z hz.le).not_ge hz'.le
  rw [e] at hz'
  have he' := B.no_both h (B.time (-n) z) hz'.le
  change B.gap (B.time n (B.time (-n) z)) < 0 at he'
  rw [← System.add,add_neg_cancel,System.zero] at he'
  exact he'.not_ge hz.le

theorem avoids (C : B.Film) : C.model.Avoids B.R := by
  constructor
  · obtain ⟨j,h⟩ := B.eleven C (Classical.arbitrary _)
    exact ⟨_,h⟩
  rintro ⟨n,hr,hp,⟨_,z,hz,rfl⟩,hy,he⟩
  change z.2 (0+(n:ℤ)) = true at he
  rw [zero_add] at he
  exact hull_no_pair (C.sub hz) B.misses hr hp hy he

end Katznelson.Eleven.Tempo
end
