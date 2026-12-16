module
public import Katznelson.ListSafe

/-! Separating the lower deterministic circuit from its incoming randomly matched quaternion values. The terminal multipliers each occur exactly once. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

structure Lower where
  gate : Bool → ℕ → ℕ → ℕ → Gate
  h : Bool → ℕ → ℕ → ℕ → Spin
  c : Bool → ℕ → Spin
  g : Bool → ℕ → Spin

structure Upper (t : ℕ) where
  u : Slot t → Spin
  v : Slot t → Spin

variable {t : ℕ}
namespace Mesh
variable (M : Mesh t) (L : Lower) (U : Upper t) (x : M.Draw)

def feed (a : Bool) (i j : ℕ) : Spin :=
  if hi : i < t then
    if hj : j < q i then
      M.marks U.u U.v x (.inr (a,⟨⟨i,hi⟩,⟨j,hj⟩⟩))
    else 1
  else 1

def early (a : Bool) (i j : ℕ) : Spin :=
  walk (t-i) (L.gate a i j) (L.h a i j) (M.feed U x a i j)

def line (a : Bool) (i : ℕ) : Spin :=
  chain (q i) (M.early L U x a i) * L.g a i

def machine (s : Axle) : Spin :=
  (if s.2 then chain t (L.c s.1) else chain t (M.line L U x s.1)) *
    M.marks U.u U.v x (.inl s)

theorem line_fixed (s : Axle) (b : Fin M.m) (a : Bool) :
    M.line L U (Function.update x (.inl s) b) a = M.line L U x a := by
  have he : M.feed U (Function.update x (.inl s) b) a = M.feed U x a := by
    funext i j
    simp [feed,marks,pick]
  funext i
  unfold line early
  rw [he]

theorem flexible : M.Flexible (M.machine L U) := by
  intro s x
  let a := if s.2 then chain t (L.c s.1) else chain t (M.line L U x s.1)
  refine ⟨a * U.u (.inl s),U.v (.inl s),fun i => ?_⟩
  unfold machine
  rw [M.line_fixed]
  simp [a,marks,pick,Pairing.twist,mul_assoc]

end Mesh

end Katznelson.Refresh
end
