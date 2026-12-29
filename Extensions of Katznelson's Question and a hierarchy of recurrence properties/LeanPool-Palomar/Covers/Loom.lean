module
public import Revision.TMotion

/-! A compact inverse sequence with independent control coordinates at each level. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion

abbrev Dial := ℕ → Torus
abbrev Deck := ℕ → Dial

structure Loom where
  B : ℕ → Type
  [tp : ∀ j, TopologicalSpace (B j)]
  [cp : ∀ j, CompactSpace (B j)]
  [mt : ∀ j, MetrizableSpace (B j)]
  [ne : ∀ j, Nonempty (B j)]
  step : ∀ j, Dial → B (j+1) → B j
  cont : ∀ j, Continuous (Function.uncurry (step j))

attribute [instance] Loom.tp Loom.cp Loom.mt Loom.ne

namespace Loom
variable (S : Loom)
abbrev States := ∀ t, S.B t
abbrev Row := Deck × S.States
def link (j : ℕ) := {x : S.Row | x.2 j = S.step j (x.1 j) (x.2 (j+1))}
def rows : Set S.Row := ⋂ j, S.link j
abbrev Space := ↥S.rows

theorem link_closed (j : ℕ) : IsClosed (S.link j) :=
  let c : Continuous (fun x : S.Row => (x.1 j,x.2 (j+1))) :=
    ((continuous_apply j).comp continuous_fst).prodMk
      ((continuous_apply (j+1)).comp continuous_snd)
  isClosed_eq ((continuous_apply j).comp continuous_snd) ((S.cont j).comp c)

theorem closed : IsClosed S.rows := isClosed_iInter S.link_closed

instance compact : CompactSpace S.Space := isCompact_iff_compactSpace.mp S.closed.isCompact

def go : ℕ → ∀ j, S.Row → S.B j
  | 0,j,x => x.2 j
  | k+1,j,x => S.step j (x.1 j) (go k (j+1) x)

theorem go_cont (k j : ℕ) : Continuous (S.go k j) := by
  induction k generalizing j with
  | zero => exact (continuous_apply _).comp continuous_snd
  | succ k ih =>
    exact (S.cont j).comp (((continuous_apply j).comp continuous_fst).prodMk (ih (j+1)))

def fold (n : ℕ) (x : S.Row) : S.Row := (x.1,fun j => S.go (n-j) j x)

theorem fold_cont (n : ℕ) : Continuous (S.fold n) :=
  continuous_fst.prodMk (continuous_pi fun j => S.go_cont (n-j) j)

theorem after {n j : ℕ} (hj : n ≤ j) (x : S.Row) : (S.fold n x).2 j = x.2 j := by
  simp only [fold,Nat.sub_eq_zero_of_le hj,go]

theorem before {n j : ℕ} (hj : j < n) (x : S.Row) : S.fold n x ∈ S.link j := by
  change S.go (n-j) j x = S.step j _ (S.go (n-(j+1)) (j+1) x)
  rw [show n-j = n-(j+1)+1 by omega,go]
  rfl
end Loom

end Katznelson.Eleven
end
