module
public import Covers.RelayCont

/-! The two local laws for passing an ideal signal along the guard network. -/
@[expose] public section
noncomputable section
namespace Katznelson.Watch
open Set Topology Filter Function Spin Iris Gears
open scoped Quaternion
open Filter

structure Flow (p : ℕ → Panel) where
  g : ℕ → Gates
  s : ℕ → Panel
  recurs : ∀ t k, s t k = step t (g t) (s (t+1)) k * p t k

namespace Flow
variable {p : ℕ → Panel} (x : Flow p)
abbrev arm (t : ℕ) := branch t (x.g t) (x.s (t+1))
abbrev line (t : ℕ) := tap t (x.g t) (x.s (t+1))

theorem value (t : ℕ) (b : Bool) (v : Socket) :
    x.s t (channel b v) =
      (pack t).fuse (x.arm t b v) (fun _ => 1) * p t (channel b v) := x.recurs _ _

theorem output (t : ℕ) (u : Option ℕ) :
    x.s t (main u) = (pack t).fuse (drop t (x.s (t+1) (main u))) (x.line t u) * p t (main u) := by
  rw [x.recurs,step_main]; rfl

end Flow

theorem backwards {P : ℕ → Prop} {n b : ℕ} (he : P b)
    (h : ∀ t, n ≤ t → t < b → P (t+1) → P t) (hn : n ≤ b) : P n := by
  suffices aux : ∀ j ≤ b, n ≤ j → P j from aux n hn le_rfl
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => exact fun _ => he
  | of_succ i hi ih => exact fun hn' => h i hn' hi (ih (by omega))

theorem tailwards {P : ℕ → Prop} {n : ℕ} (he : ∀ᶠ t in atTop, P t)
    (h : ∀ t, n ≤ t → P (t+1) → P t) : P n := by
  obtain ⟨b,hb,hb'⟩ := (he.and (eventually_ge_atTop n)).exists
  exact backwards hb (fun t ht _ => h t ht) hb'

end Katznelson.Watch
end
