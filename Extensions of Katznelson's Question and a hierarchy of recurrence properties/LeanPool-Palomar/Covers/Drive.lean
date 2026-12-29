module
public import Covers.Tape
public import Covers.Rate

/-! Independent slots are addressed above the four reserved torus coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Gears.UnitAt Routing Loom Stages Spin

variable {r : Specs} {S : Set Profile} {P : Plan S} {A : Factory r}

def coin (x : Torus) : Belief.Law.Coin :=
  ⟨(ch 1 x).re,(Complex.abs_re_le_norm _).trans (ch_norm _ _).le⟩

theorem coin_cont : Continuous coin := (Complex.continuous_re.comp (ch_cont 1)).subtype_mk _

def slotNo (v : Stages.Slot) := (Countable.exists_injective_nat Stages.Slot).choose v + 4

theorem slotNo_ge (v : Stages.Slot) : 4 ≤ slotNo v := Nat.le_add_left _ _
theorem slotNo_inj : Injective slotNo := fun _ _ he =>
  (Countable.exists_injective_nat Stages.Slot).choose_spec (Nat.add_right_cancel he)

abbrev Refresh := C(Torus,Spin)
abbrev Install := ℕ → Refresh

def fill (F : Refresh) (d : Dial) : Locks := fun v => F (d (slotNo v))

theorem fill_cont (F : Refresh) : Continuous (fill F) :=
  continuous_pi fun _ => F.continuous.comp (continuous_apply _)

theorem fill_eq (F : Refresh) (d : Dial) {q : Dial} (h : quiet q) :
    fill F (q+d) = fill F d := by
  funext v
  rw [fill,fill,Pi.add_apply,h _ (le_trans (by decide : 3 ≤ 4) (slotNo_ge v)),zero_add]

def front (P : Plan S) (A : Factory r) (t : ℕ) (d : Dial) :=
  raw (choices P t) (A t) (d 1) (d 2) (coin (d 3))

theorem front_cont (P : Plan S) (A : Factory r) (t : ℕ) : Continuous (front P A t) :=
  (raw_cont _ _).comp (f:=fun d : Dial => (d 1,d 2,coin (d 3)))
    ((continuous_apply _).prodMk ((continuous_apply _).prodMk (coin_cont.comp (continuous_apply _))))

end Katznelson.Eleven
end
