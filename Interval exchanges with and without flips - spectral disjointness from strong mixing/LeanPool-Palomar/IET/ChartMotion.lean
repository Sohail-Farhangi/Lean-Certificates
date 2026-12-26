module
public import IET.ChartValid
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

theorem branch_cont {X : Type} [TopologicalSpace X] (a : Prop) [Decidable a] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun z => if a then f z else g z) := by
  by_cases h : a <;> simp [h,hf,hg]

omit [Fintype ι] in
theorem rawContinuous (i : ι) :
    Continuous (fun z : (ι → ℝ) × (ι → ℝ) => p.newX z.1 z.2 i) ∧
    Continuous (fun z : (ι → ℝ) × (ι → ℝ) => p.newY z.1 z.2 i) ∧
    Continuous (fun w : ι → ℝ => cut w p.win p.lose i) := by
  have hs : Continuous (fun z : (ι → ℝ) × (ι → ℝ) =>
      shrink z.1 z.2 p.left p.win p.lose i) := by
    unfold shrink start
    apply branch_cont
    · apply Continuous.add
      · fun_prop
      · exact branch_cont _ (by fun_prop) continuous_const
    fun_prop
  have ht : Continuous (fun z : (ι → ℝ) × (ι → ℝ) =>
      splitAt z.1 z.2 p.left p.win p.lose i) := by
    unfold splitAt offset
    apply branch_cont _ _ hs
    apply Continuous.add
    · fun_prop
    exact branch_cont _ continuous_const (by fun_prop)
  unfold newX newY cut
  exact ⟨branch_cont _ hs ht,branch_cont _ ht hs,branch_cont _ (by fun_prop) (by fun_prop)⟩

variable {K : ℕ → Layout ι} {R : ℕ → ι → ℝ}

theorem base_limit (hx : Matches K R L r id) (h : p.valid L) (he : ∀ n, p.valid (K n)) :
    Tendsto (fun n => (p.base (he n)).u) atTop (𝓝 (p.base h).u) ∧
    Tendsto (fun n => (p.base (he n)).a) atTop (𝓝 (p.base h).a) := by
  constructor
  · simp only [base,subbase,trim]
    by_cases h' : p.left = true
    · simp only [h',ite_true]
      exact hx.w _
    simp [h']
  exact tendsto_const_nhds.sub (hx.w p.lose)

theorem cost_limit (hx : Matches K R L r id) (w : List ι) :
    Tendsto (fun n => cost (R n) w) atTop (𝓝 (cost r w)) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [cost_cons]
    exact (hx.time i).add ih

theorem move_limit (hx : Matches K R L r id) (h : p.valid L) (he : ∀ n, p.valid (K n)) :
    Matches (fun n => (p.pair (he n)).1) (fun n => (p.pair (he n)).2.roof (R n))
      (p.pair h).1 ((p.pair h).2.roof r) id := by
  obtain ⟨hu,ha⟩ := p.base_limit hx h he
  have hw : Tendsto (fun n => (K n).w) atTop (𝓝 L.w) := tendsto_pi_nhds.mpr hx.w
  have ht : Tendsto (fun n => (K n).x) atTop (𝓝 L.x) := tendsto_pi_nhds.mpr hx.x
  have hb : Tendsto (fun n => (K n).y) atTop (𝓝 L.y) := tendsto_pi_nhds.mpr hx.y
  constructor <;> intro i
  · simp only [id_eq, source,Base.scale]
    have hh := ((p.rawContinuous i).1.tendsto _).comp (ht.prodMk_nhds hw)
    exact (hh.sub hu).div ha (p.base h).pos.ne'
  · simp only [id_eq, target,Base.scale]
    have hh := ((p.rawContinuous i).2.1.tendsto _).comp (hb.prodMk_nhds hw)
    exact (hh.sub hu).div ha (p.base h).pos.ne'
  · simp only [id_eq, widths]
    exact (((p.rawContinuous i).2.2.tendsto _).comp hw).div ha (p.base h).pos.ne'
  simp only [id_eq,Induction.roof,word]
  exact ha.mul (cost_limit hx (p.letters i))

end Op
end
end IET.Chart
