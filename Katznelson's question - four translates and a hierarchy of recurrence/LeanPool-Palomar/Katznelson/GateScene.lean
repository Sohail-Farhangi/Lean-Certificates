module
public import Katznelson.GateShare

/-! Finite-cutoff states. A gate's final index is the offset u from its channel's initial position i, so the absolute rank is i+u. -/
@[expose] public section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

open Reading

structure Cut where
  n : ℕ
  B : ℕ → ℕ
  k : ℕ → ℕ
  ρ : ℕ → Bool
  p : ℕ → Profile
  fallback : Profile
  h : Bool → ℕ → ℕ → ℕ → Spin
  c : Bool → ℕ → Spin
  g : Bool → ℕ → Spin
  z : ℕ → Code

structure View where
  gate : Bool → ℕ → ℕ → ℕ → Gate
  P : ℕ → Spin
  bad : ℕ → Bool
  w : ℕ → ℤ

variable (K : Cut)

def W (x : View) (a : Bool) (i j : ℕ) :=
  walk (K.n-i) (x.gate a i j) (K.h a i j) 1
def row (x : View) (a : Bool) (i : ℕ) :=
  chain (K.B i) (W K x a i) * K.g a i
def G (x : View) (a : Bool) := chain K.n (row K x a)
def cell (x : View) (a : Bool) (t : ℕ) :=
  (if K.ρ t = a then x.P t else 1) * K.c a t
def C (x : View) (a : Bool) := chain K.n (cell K x a)
def aux (x : View) (a : Bool) := (label (G K x a),label (C K x a))

def Still (x y : View) (a : Bool) (i j : ℕ) :=
  ∀ u < K.n-i, Close (tolerance i j u) (y.gate a i j u) (x.gate a i j u)

def QuietRow (x y : View) (a : Bool) (i : ℕ) :=
  ∀ j < K.B i, Still K x y a i j

theorem small_W {x y : View} {a : Bool} {i j : ℕ} (h : Still K x y a i j) :
    dist (W K y a i j) (W K x a i j) ≤ share (share (1/4) i) j :=
  (stable (fun u => (charged i j u).le) (approved i j) _ _ _ _ h _).trans
    (cap (by unfold share; positivity) _)

theorem small_row {x y : View} {a : Bool} {i : ℕ} (h : QuietRow K x y a i) :
    dist (row K y a i) (row K x a i) ≤ share (1/4) i := by
  unfold row
  rw [spin_right]
  exact (chain_dist (K.B i) _ _ (share (share _ i))
    (fun j hj => small_W K (h j hj))).trans (cap (by unfold share; positivity) _)

theorem small_G {x y : View} {a : Bool} (h : ∀ i < K.n, QuietRow K x y a i) :
    dist (G K y a) (G K x a) ≤ 1/4 :=
  (chain_dist K.n _ _ (share (1/4)) (fun i hi => small_row K (h i hi))).trans
    (cap (by norm_num) _)

end Katznelson.Palette
end
