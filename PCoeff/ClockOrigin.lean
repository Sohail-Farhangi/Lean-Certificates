module

public import PCoeff.RowLabel
public import PCoeff.ClockOpen
public import PCoeff.GuardPR

/-! # A fixed normalized starting exchange for the absolute clock -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}


open SectionMap

structure Origin (r : Rows (Fin k)) where
  base : Rows (Fin k)
  path : List (Arrow (Fin k))
  σ : Equiv.Perm (Fin k)
  π : Equiv.Perm (Fin k)
  valid : base.Valid
  absolute : Absolute base
  walk : Walk base path r
  earlier : Reach r base
  label : ∀ x, base.iet x = exchange π (x ∘ σ)

theorem origin_exists (hr : Standard r) : Nonempty (Origin r) := by
  obtain ⟨b,hb,ha,h₁,⟨l,h₂⟩,_⟩ := get_absolute hr
  obtain ⟨σ,π,h⟩ := Order.label hb
  exact ⟨b,l,σ,π,hb,ha,h₂,h₁,h⟩

namespace Origin
variable (O : Origin r)
def startAt := project (product ℝ O.path)
def reindex (x : Fin k → ℝ) := O.startAt x ∘ O.σ
def old (x : Fin k → ℝ) := O.base.iet (O.startAt x)

theorem old_eq (x : Fin k → ℝ) : O.old x = exchange O.π (O.reindex x) := O.label _

theorem normalized [NeZero k] (hx : Normalized x) : Normalized (O.startAt x) := by
  exact ((O.walk.branch_iff (x:=O.startAt x) (y:=x)).mpr ⟨hx,rfl⟩).1

theorem norm_index [NeZero k] (hx : Normalized x) : Normalized (O.reindex x) :=
  Order.label_norm (O.normalized hx) _

end Origin

end Clock

end PMix.Fixed
