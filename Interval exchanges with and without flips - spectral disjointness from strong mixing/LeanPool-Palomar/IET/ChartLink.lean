module
public import IET.ChartLabel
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

open IET.Boundary Mixing
variable {σ : Measure Frequency} {m c : ℝ}


variable {N : ℕ}

def Link (X : State T ι σ m c) (e : Label ι N) (Y : State T ι σ m c) : Prop :=
  c ≤ X.L.w e.letter * X.r e.letter ∧ Y.ν = e.transport X.ν ∧
    ∃ A : Output X.L, Output.Runs X.L e.steps A ∧ A.B.u = X.L.x e.letter ∧
      A.B.a = X.L.w e.letter ∧ A.P = Y.L ∧ A.I.roof X.r = Y.r

theorem Layout.equal {P L : Layout ι} (hx : ∀ i, P.x i = L.x i) (hy : ∀ i, P.y i = L.y i)
    (hw : ∀ i, P.w i = L.w i) : P = L := by
  cases P
  cases L
  have := funext hx
  have := funext hy
  have := funext hw
  simp only at *
  congr

theorem Link.closed (ht : IntervalModel 0 1 uniform T)
    {f : Lp ℂ 2 uniform} (hl : Live ht.preserves f) (e : Label ι N) :
    IsClosed {z : State T ι σ m c × State T ι σ m c | Link z.1 e z.2} := by
  have := State.probability_metrizable (ι := ι)
  apply IsSeqClosed.isClosed
  intro z y he hz
  let X (n : ℕ) := (z n).1
  let Y (n : ℕ) := (z n).2
  obtain ⟨hX,hν⟩ := State.tendsto_iff.mp (show Tendsto X atTop (𝓝 y.1) from hz.fst_nhds)
  obtain ⟨hY,hμ⟩ := State.tendsto_iff.mp (show Tendsto Y atTop (𝓝 y.2) from hz.snd_nhds)
  have hh (n : ℕ) : Link (X n) e (Y n) := he n
  refine ⟨ge_of_tendsto' ((hX.w _).mul (hX.time _)) (fun n => (hh n).1), ?_, ?_⟩
  · exact tendsto_nhds_unique hμ (((e.continuous.tendsto _).comp hν).congr'
      (.of_forall fun n => (hh n).2.1.symm))
  choose A hA hu ha hP hr using fun n => (hh n).2.2
  obtain ⟨B,hB,hm,h₁,h₂⟩ := Output.run_limit y.1.minimal ht hl hX e.steps A hA
  refine ⟨B,hB,tendsto_nhds_unique h₁ ?_,tendsto_nhds_unique h₂ ?_,?_,?_⟩
  · exact (hX.x _).congr' (.of_forall fun n => (hu n).symm)
  · exact (hX.w _).congr' (.of_forall fun n => (ha n).symm)
  · apply Layout.equal
    · intro i
      exact tendsto_nhds_unique (hm.x i) ((hY.x i).congr'
        (.of_forall fun n => congrArg (fun L => Layout.x L i) (hP n).symm))
    · intro i
      exact tendsto_nhds_unique (hm.y i) ((hY.y i).congr'
        (.of_forall fun n => congrArg (fun L => Layout.y L i) (hP n).symm))
    intro i
    exact tendsto_nhds_unique (hm.w i) ((hY.w i).congr'
      (.of_forall fun n => congrArg (fun L => Layout.w L i) (hP n).symm))
  funext i
  exact tendsto_nhds_unique (hm.time i) ((hY.time i).congr'
    (.of_forall fun n => congrFun (hr n).symm i))

theorem successor (ht : IntervalModel 0 1 uniform T)
    {f : Lp ℂ 2 uniform} (hl : Live ht.preserves f) (ι : Type) [Fintype ι]
    (σ : Measure Frequency) (m : ℝ) {c : ℝ} (hc : 0 < c)
    (hmc : c = m / Fintype.card ι) :
    ∃ N : ℕ, ∀ X : State T ι σ m c, ∃ (e : Label ι N) (Y : State T ι σ m c), Link X e Y := by
  obtain ⟨N,hN⟩ := uniform_acceleration ht hl ι m hc
  refine ⟨N,?_⟩
  intro X
  obtain ⟨i,hi⟩ := heavy X.L X.r
  rw [X.volume,← hmc] at hi
  obtain ⟨Q,D,I,n,hI,hn,hu,ha⟩ := hN X.L X.r X.minimal X.volume X.lower i
  obtain ⟨w,hw,hr⟩ := Output.encode hI
  let e : Label ι N := ⟨i,w,hw.le.trans hn⟩
  have hM : HasLaw T Q (I.roof X.r) σ (e.transport X.ν : Measure _) :=
    X.law.transport I e.D (e.D_spec (A := ⟨Q,D,I⟩) hr)
  let Y : State T ι σ m c := ⟨Q,I.roof X.r,e.transport X.ν,I.minimal X.minimal rfl,
    (hI.balanced.volume _).trans X.volume,fun j =>
      hi.trans (I.target_lower X.minimal.pos hu ha j),hM⟩
  exact ⟨e,Y,hi,rfl,⟨Q,D,I⟩,hr,hu,ha,rfl,rfl⟩

end
end IET.Chart
