module
public import IET.ChartSlide

/-! # Locally constant row orders and the infinite tower -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical
open Compress Step
variable {T : ℝ → ℝ} {ι : Type} [Fintype ι]
    {L P : Layout ι} {C : Base} {r : ι → ℝ}

open IET.Boundary Mixing
variable {σ : Measure Frequency} {m c : ℝ}


variable {N : ℕ}


namespace Dynamics

theorem locally_constant {Y : Type} [TopologicalSpace Y] (w x : Y → ι → ℝ)
    (hc : Continuous x) (hw : ∀ y i, 0 < w y i) (hr : ∀ y, Row unitBase (w y) (x y))
    (y : Y) : ∀ᶠ z in 𝓝 y, ordering (x z) = ordering (x y) := by
  have H : ∀ᶠ z in 𝓝 y, ∀ i j, x y i < x y j → x z i < x z j := by
    simp only [eventually_all]
    intro i j hij
    exact (isOpen_lt ((continuous_apply i).comp hc) ((continuous_apply j).comp hc)).mem_nhds hij
  filter_upwards [H] with z hz
  exact (hr z).unique (hw z) (ordering_all _) (((hr y).sorted (hw y)).imp
    fun {i j} hij => hz i j ((lt_add_of_pos_right _ (hw y i)).trans_le hij))

def upper (x : X T ι σ m c N) := ordering (state x).L.x
def lower (x : X T ι σ m c N) := ordering (state x).L.y

theorem upper_local (x : X T ι σ m c N) :
    ∀ᶠ z in 𝓝 x, upper z = upper x :=
  locally_constant (fun z => (state z).L.w) _ (State.continuous_x.comp continuous_state)
    (fun z => (state z).L.pos) (fun z => top (state z).L) x

theorem lower_local (x : X T ι σ m c N) :
    ∀ᶠ z in 𝓝 x, lower z = lower x :=
  locally_constant (fun z => (state z).L.w) _ (State.continuous_y.comp continuous_state)
    (fun z => (state z).L.pos) (fun z => bot (state z).L) x

theorem upper_order (x : X T ι σ m c N) : Vertex.OrderList (upper x) :=
  ⟨ordering_nd _,ordering_all _⟩

theorem lower_order (x : X T ι σ m c N) : Vertex.OrderList (lower x) :=
  ⟨ordering_nd _,ordering_all _⟩

variable [DecidableEq ι]

theorem slide (x : X T ι σ m c N) :
    Slide.Moves (upper x) (lower x) (upper (shift x)) (lower (shift x)) (arrow x).word :=
  (edge x).moves.slide

def tower (x : X T ι σ m c N) :
    Slide.Tower ι (fun n => (arrow (shift^[n] x)).word) where
  top n := upper (shift^[n] x)
  bot n := lower (shift^[n] x)
  upper n := upper_order _
  lower n := lower_order _
  move n := by
    rw [Function.iterate_succ_apply']
    exact slide _

end Dynamics
end
end IET.Chart
