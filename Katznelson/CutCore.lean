module
public import Katznelson.CutLimit

/-! Retain only the finite colors, selected profiles and low digits in the displayed alphabet. All are continuous observations of these names. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

namespace Core
variable {Y : Type} [TopologicalSpace Y] {T : System Y} {u : ℕ → Y}
variable (C : Core T u)

instance inhabited : Nonempty C.space := C.ne.to_subtype
instance compact [CompactSpace Y] : CompactSpace C.space := isCompact_iff_compactSpace.mp C.closed.isCompact
abbrev act := T.Restricted _ C.invariant

theorem pass {A : Set Y} (hc : IsClosed A)
    (h : ∀ᶠ n in atTop, ∀ a : ℤ, T a (u n) ∈ A) (x : C.space) :
    x.val ∈ A := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  have hs : beyond T u k ⊆ A := by
    rintro _ ⟨m,hm,a,rfl⟩
    exact hk m hm a
  exact closure_minimal hs hc (mem_iInter.mp (C.sub x.property) k)

end Core

abbrev Letter (V : ℕ → ℕ) := Paint × (ℕ → Profile) × (∀ i : ℕ, Fin (V i))
abbrev Stream (V : ℕ → ℕ) := ℤ → Letter V
abbrev move (V : ℕ → ℕ) := System.shift (Letter V)

def paint {V : ℕ → ℕ} (x : Stream V) := (x 0).1
def answer {V : ℕ → ℕ} (i : ℕ) (x : Stream V) := (x 0).2.1 i
def digit {V : ℕ → ℕ} (i : ℕ) (x : Stream V) : ℤ := ((x 0).2.2 i).val

variable {V : ℕ → ℕ}

theorem paint_cont : Continuous (paint (V:=V)) := (continuous_apply (0:ℤ)).fst
theorem answer_cont (i : ℕ) : Continuous (answer (V:=V) i) :=
  (continuous_apply i).comp (continuous_apply (0:ℤ)).snd.fst
theorem digit_cont (i : ℕ) : Continuous (digit (V:=V) i) :=
  (continuous_of_discreteTopology (f:=fun a : Fin (V i) => (a.val:ℤ))).comp
    ((continuous_apply i).comp (continuous_apply (0:ℤ)).snd.snd)

theorem compact_stream : CompactSpace (Stream V) := by unfold Stream Letter Paint Aux; infer_instance
theorem stream_metrizable {B : Type} [TopologicalSpace B] [CompactSpace B]
    [MetrizableSpace B] : MetrizableSpace (ℤ → B) := by infer_instance

theorem metric_stream : MetrizableSpace (Stream V) := by
  have h : MetrizableSpace (Letter V) := by unfold Letter; infer_instance
  exact stream_metrizable (B := Letter V)
theorem discrete_paint : DiscreteTopology Paint := by unfold Paint Aux; infer_instance

end Katznelson.Limit
end
