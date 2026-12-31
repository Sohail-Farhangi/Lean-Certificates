module

public import PMix.TrialsReverse
public import PMix.Avoids

/-! # The same local obstruction may be avoided on a forward or a backward ray -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed.LocalTest

open PMix.Tree PMix.Window Real Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Dictionary ι}
  {E F : ℕ → List ι → Prop}

theorem reverse_ev (P : Dictionary ι) (j b n : ℕ) (f : List ι → ℝ) :
    P.iid.ev j n (fun w ↦ f w.reverse) = P.iid.ev b n f := by
  induction n generalizing j b f with
  | zero => rfl
  | succ n ih =>
    rw [Trials.ev,Trials.reverse_split _ b n 1,Trials.ev]
    apply sum_congr rfl
    intro i _
    change P.free i * _ = P.free i * P.iid.ev b n (fun v ↦ f (v ++ [i]))
    simp only [List.reverse_cons]
    exact congrArg (P.free i * ·) (ih (j+1) b (fun w ↦ f (w ++ [i])))

abbrev Scarce (P : Dictionary ι) (E : ℕ → List ι → Prop) :=
  RareTest P (fun _ ↦ E)

theorem flip (h : Scarce P E) : Scarce P (fun n w ↦ E n w.reverse) := by
  obtain ⟨C,γ,hc,hg,he⟩ := h
  refine ⟨C,γ,hc,hg,?_⟩
  filter_upwards [he] with n hn u
  exact (reverse_ev P u.length u.length n (fun w ↦ flagOf (E n w))).le.trans (hn u)

end PMix.Fixed.LocalTest
