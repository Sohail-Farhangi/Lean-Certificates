module
public import IET.ChartWalk

/-! # Realizability is preserved under a fixed finite induction -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section

variable {T : ℝ → ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {L : Layout ι} {P : Layout κ} {C : Base} {i : ι} {j : κ}
    {r : ι → ℝ} {ε : ℕ → ℝ}

/-- The data needed for reinduction. The return words are recorded,
including a marked boundary even if adjacent translations agree. -/
structure Induction (L : Layout ι) (P : Layout κ) (C : Base) where
  word : κ → List ι
  walk : ∀ j, Walk L C (P.openCell j) 0 (word j)
  shift : ∀ j, cost L.shift (word j) = C.a * P.shift j

namespace Induction
variable (I : Induction L P C)

def roof (r : ι → ℝ) (j : κ) := C.a * cost r (I.word j)

theorem roof_pos (hr : ∀ i, 0 < r i) (j : κ) : 0 < I.roof r j := by
  apply mul_pos C.pos
  have hh {s : Set ℝ} {u : ℝ} {w : List ι} (hw : Walk L C s u w) : 0 < cost r w := by
    induction hw with
    | single => simp [hr]
    | cons _ _ _ ih => rw [cost_cons]; exact add_pos (hr _) ih
  exact hh (I.walk j)

theorem landing (j : κ) (z : ℝ) (hz : z ∈ P.openCell j) :
    C.coord z + cost L.shift (I.word j) ∈ C.J := by
  rw [I.shift]
  have h₁ : 0 < z + P.shift j := by
    unfold Layout.shift
    linarith [hz.1,(P.target j).1]
  have h₂ : z + P.shift j < 1 := by
    unfold Layout.shift
    linarith [hz.2,(P.target j).2]
  unfold Base.coord Base.J
  constructor
  · linarith [mul_pos C.pos h₁]
  linarith [mul_lt_of_lt_one_right C.pos h₂]

theorem returns (D : ∀ n, Approx T L r (ε n)) (hε : Tendsto ε atTop (𝓝 0))
    (j : κ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, Branch T ((D n).B.sub C) (P.core j t)
      (cost (D n).h (I.word j)) (cost (D n).d (I.word j) / C.a) := by
  have hs := (I.walk j).follow ht hε D (v := fun _ => 0) tendsto_const_nhds
  simp only [zero_add] at hs
  have he := persistent (R := fun x => x ∈ C.J) ht
    (shift_limit hε D (I.word j)) (I.landing j)
  filter_upwards [hs,he] with n hn h₁ using hn.close (P.core_sub j ht) h₁

theorem times (D : ∀ n, Approx T L r (ε n)) (hε : Tendsto ε atTop (𝓝 0)) (j : κ) :
    Tendsto (fun n => ((D n).B.sub C).a * cost (D n).h (I.word j))
      atTop (𝓝 (I.roof r j)) := by
  apply ((time_limit hε D (I.word j)).const_mul C.a).congr'
  apply Eventually.of_forall
  intro n
  change C.a * ((D n).B.a * _) = (D n).B.a * C.a * _
  ring

theorem shifts (D : ∀ n, Approx T L r (ε n)) (hε : Tendsto ε atTop (𝓝 0)) (j : κ) :
    Tendsto (fun n => cost (D n).d (I.word j) / C.a) atTop (𝓝 (P.shift j)) := by
  have hh := (shift_limit hε D (I.word j)).div_const C.a
  rw [I.shift, mul_div_cancel_left₀ _ C.pos.ne'] at hh
  exact hh

theorem realized (h : Realized T L r) : Realized T P (I.roof r) := by
  obtain ⟨ε,_,hε,ha⟩ := approximants h
  let D (n : ℕ) := (ha n).some
  intro t ht
  have hs : Tendsto (fun n => (D n).B.a) atTop (𝓝 0) :=
    squeeze_zero (fun n => (D n).B.pos.le) (fun n => (D n).small) hε
  have hm : Tendsto (fun n => ((D n).B.sub C).a) atTop (𝓝 0) := by
    simpa [Base.sub] using hs.mul_const C.a
  have hh (j : κ) := (I.returns D hε j ht).and
    ((Metric.tendsto_nhds.mp (I.times D hε j) t ht).and
    (Metric.tendsto_nhds.mp (I.shifts D hε j) t ht))
  obtain ⟨n,hn,hj⟩ := ((hm.eventually (gt_mem_nhds ht)).and (eventually_all.mpr hh)).exists
  refine ⟨(D n).B.sub C, fun j => cost (D n).h (I.word j),
    fun j => cost (D n).d (I.word j) / C.a, hn.le, ?_, ?_, fun j => (hj j).1⟩
  · intro j
    have hx := (hj j).2.1
    rw [Real.dist_eq] at hx
    exact hx.le
  intro j
  have hx := (hj j).2.2
  rw [Real.dist_eq] at hx
  exact hx.le

theorem card (h : Minimal T L r) (I : Induction L P C) :
    Fintype.card ι ≤ Fintype.card κ :=
  h.least _ ⟨κ,_,P,I.roof r,rfl,I.roof_pos h.pos,I.realized h.realized⟩

end Induction

end
end IET.Chart
