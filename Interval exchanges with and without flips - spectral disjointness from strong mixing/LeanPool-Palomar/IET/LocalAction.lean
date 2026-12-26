module

public import IET.LocalLong
public import IET.LocalTransform

/-! # Phase transport for all depths, in moving frame coordinates -/

@[expose] public section
noncomputable section
namespace IET.Chart.Dynamics.Mark

open IET.Clock IET.Boundary IET.Prefix IET.Hierarchy Filter MeasureTheory Set Mixing ProbabilityTheory
open scoped Topology Classical Matrix

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {σ : Measure Frequency}
  {m c : ℝ} {N k a t : ℕ} (M : Mark T ι σ m c N k a t)

local notation "Ω" => X T ι σ m c N
local notation "Y" => Phase (Lattice a)
local notation "H" => Phase (Lattice t)

local instance (k : ℕ) : Countable (Multiplicative (Lattice k)) :=
  Multiplicative.ofAdd.surjective.countable


def total (p : (Ω × Y) × H) := assemble M.E.e (p.1.2,p.2)
def θ (z : Y) := Clock.pull (Clock.fst M.E.e) z

theorem total_continuous : Continuous M.total :=
  ((Clock.pull (Clock.fst M.E.e)).continuous.comp continuous_fst.snd).mul
    ((Clock.pull (Clock.snd M.E.e)).continuous.comp continuous_snd)

variable [Fact (0 < c)]

theorem S_iterate (n : ℕ) (p : Ω × Y) :
    (M.S^[n] p).1 = shift^[n] p.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' shift,M.S_first,ih]

theorem skew_fst (n : ℕ) (p : (Ω × Y) × H) : (M.skew^[n] p).1 = M.S^[n] p.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (⇑M.S),← ih]
    rfl

theorem skew_base (n : ℕ) (p : (Ω × Y) × H) :
    (M.skew^[n] p).1.1 = shift^[n] p.1.1 := by
  rw [skew_fst,S_iterate]

theorem next_total (p : (Ω × Y) × H) :
    M.total (M.skew p) = Clock.pull (M.transfer p.1.1).full.toAddMonoidHom (M.total p) :=
  (M.transfer p.1.1).phases p.1.2 p.2

theorem long_total (n : ℕ) (p : (Ω × Y) × H) :
    M.total (M.skew^[n] p) =
      Clock.pull (M.long p.1.1 n).full.toAddMonoidHom (M.total p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',next_total,ih,skew_base]
    rfl

theorem skew_long (n : ℕ) (p : Ω × Y) (χ : H) :
    M.skew^[n] (p,χ) = (M.S^[n] p,
      phaseMap (M.long p.1 n).time ((M.long p.1 n).bias p.2) χ) := by
  apply Prod.ext
  · exact M.skew_fst _ _
  let F := M.long p.1 n
  have he : M.total (M.skew^[n] (p,χ)) = assemble M.E.e (F.twist p.2,F.act p.2 χ) :=
    (M.long_total _ _).trans (F.phases _ _).symm
  unfold total at he
  have he' := congrArg (readPhase M.E.e) he
  rw [read_assemble,read_assemble] at he'
  exact (Prod.mk.inj he').2

end IET.Chart.Dynamics.Mark
end
