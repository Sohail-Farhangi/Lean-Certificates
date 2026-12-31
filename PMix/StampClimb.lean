module

public import PMix.TrueReverse

/-! # The exact inverse test for iterates inside one column -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

variable {a b : ℕ} {y : ℝ}


theorem base_into (hx : Normalized x) :
    MapsTo (exchange (evenOrder n) x) (base x) (base x) := by
  rw [← even_iet]
  intro u hu
  obtain ⟨i,hi⟩ := (even_valid n).top_cover hu
  exact (even_valid n).iet_mem hx.1 hi

theorem climb_into (hx : Normalized x) (a : ℕ) :
    MapsTo (climb x a) (Ico 0 1) (Ico 0 1) := by
  unfold climb
  simpa only [base,hx.2] using (base_into hx).iterate a

theorem toss_into (hx : Normalized x) (a : ℕ) :
    MapsTo (toss x a) squareUnit squareUnit :=
  fun _ hp ↦ ⟨climb_into hx a hp.1,hp.2⟩

theorem climb_inj (hx : Normalized x) (a : ℕ) :
    InjOn (climb x a) (Ico 0 1) := by
  have he : InjOn (exchange (evenOrder n) x) (base x) := by
    rw [← even_iet]
    exact (even_valid n).iet_injOn hx.1
  unfold climb
  simpa only [base,hx.2] using he.iterate (base_into hx) a

theorem climb_floor_iff (hx : Normalized x) (hy : y ∈ Ico (0:ℝ) 1) :
    climb x m y ∈ V.floorSet i (m+a) ↔ y ∈ V.floorSet i a := by
  have he : V.floorSet i (m+a) = climb x m '' V.floorSet i a := by
    unfold floorSet level climb
    rw [even_iet,Function.iterate_add,Set.image_comp]
  rw [he]
  refine ⟨?_,fun h ↦ mem_image_of_mem _ h⟩
  rintro ⟨u,hu,he⟩
  have hs := V.path.level_base (even_valid n) V.cut i a hu
  rw [base,hx.2] at hs
  exact (climb_inj hx m hs hy he) ▸ hu

end Stage
end PMix.Reversal
