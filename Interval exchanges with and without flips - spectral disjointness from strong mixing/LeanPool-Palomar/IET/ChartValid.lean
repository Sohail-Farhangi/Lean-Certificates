module
public import IET.ChartOpcode
public import IET.LocalSpace

/-! # Keeping finite Rauzy instructions in the limit -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical
open Compress Step
variable {T : ℝ → ℝ} {ι : Type} [Fintype ι]
    {L P : Layout ι} {C : Base} {r : ι → ℝ}


namespace Op
variable (p : Op ι)

def letters : ι → List ι := words p.above p.win p.lose

theorem word (h : p.valid L) : (p.pair h).2.word = p.letters := by
  rcases p with ⟨a,b,left,flag⟩
  cases flag <;> rfl

theorem elementary (h : p.valid L) : Elementary (p.pair h).2 := by
  rcases p with ⟨a,b,left,flag⟩
  cases flag
  · exact .bot h.2 h.1.1 h.1.2
  exact .top h.2 h.1.1 h.1.2

theorem ends_limit {x y : ℕ → ℝ} {a b : ℝ} {left : Bool}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (he : ∀ n, Ends left (x n) (y n)) : Ends left a b := by
  cases left
  · exact tendsto_nhds_unique (hx.add hy)
      (tendsto_const_nhds.congr' (.of_forall fun n => (show x n + y n = 1 from he n).symm))
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr'
    (.of_forall fun n => (show x n = 0 from he n).symm))

theorem valid_limit {K : ℕ → Layout ι} {R : ℕ → ι → ℝ}
    (h : Minimal T L r) (ht : IntervalModel 0 1 uniform T)
    {f : Lp ℂ 2 uniform} (hl : Live ht.preserves f)
    (hx : Matches K R L r id) (he : ∀ n, p.valid (K n)) : p.valid L := by
  refine p.strict h ht hl ⟨?_,?_⟩ ?_
  · exact ends_limit (hx.x _) (hx.w _) (fun n => (he n).1.1)
  · exact ends_limit (hx.y _) (hx.w _) (fun n => (he n).1.2)
  exact le_of_tendsto_of_tendsto' (hx.w _) (hx.w _) fun n => (he n).2.le


def newX (x w : ι → ℝ) (i : ι) : ℝ :=
  if p.above then shrink x w p.left p.win p.lose i else splitAt x w p.left p.win p.lose i

def newY (y w : ι → ℝ) (i : ι) : ℝ :=
  if p.above then splitAt y w p.left p.win p.lose i else shrink y w p.left p.win p.lose i

theorem source (h : p.valid L) (i : ι) :
    (p.pair h).1.x i = (p.base h).scale (p.newX L.x L.w i) := by
  rcases p with ⟨a,b,left,flag⟩
  cases flag <;> rfl

theorem target (h : p.valid L) (i : ι) :
    (p.pair h).1.y i = (p.base h).scale (p.newY L.y L.w i) := by
  rcases p with ⟨a,b,left,flag⟩
  cases flag <;> rfl

theorem widths (h : p.valid L) (i : ι) :
    (p.pair h).1.w i = cut L.w p.win p.lose i / (p.base h).a := by
  rcases p with ⟨a,b,left,flag⟩
  cases flag <;> rfl

end Op
end
end IET.Chart
