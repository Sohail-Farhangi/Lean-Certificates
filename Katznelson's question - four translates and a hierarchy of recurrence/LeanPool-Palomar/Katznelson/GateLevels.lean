module
public import Katznelson.GateData
public import Katznelson.Shifted

/-! An infinite sequence of equivariant maps with compatible orders, independent of the cutoff. -/
@[expose] public section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

structure Layer (m : ℕ) where
  s : ℕ
  order : 2 ≤ s
  F : UnitVector (Bool × Bool) → Spin
  cont : Continuous F
  turn : ∀ (e : ℤ) v, F (UnitVector.turn (e • root s) v) = twist m e * F v

def build (m : ℕ) (h : 2 ≤ m) : Layer m :=
  Classical.choice (by
    obtain ⟨s,hs,_,f,hf,he⟩ := finite_sphere (Bool × Bool) h
    exact ⟨⟨s,hs,f,hf,he⟩⟩)

def orders : ℕ → {m : ℕ // 2 ≤ m}
  | 0 => ⟨2,le_rfl⟩
  | n+1 => ⟨(build _ (orders n).property).s, (build _ (orders n).property).order⟩

def modulus (n : ℕ) := (orders n).val

def transform (n : ℕ) (p : Gate) (v : Spin) :=
  (build _ (orders n).property).F (gate p.1 p.2 v)

theorem transform_cont (n : ℕ) : Continuous (Function.uncurry (transform n)) :=
  (build _ (orders n).property).cont.comp gate_cont

def rotated (n : ℕ) (e : ℤ) (p : Gate) : Gate :=
  (p.1,twist (modulus (n+1)) e * p.2)

theorem equivariant (n : ℕ) (e : ℤ) (p : Gate) (v : Spin) :
    transform n (rotated n e p) (twist (modulus (n+1)) e * v) =
    twist (modulus n) e * transform n p v := by
  unfold transform rotated
  dsimp only
  rw [gate_turn]
  exact (build _ (orders n).property).turn e _

def walk : ℕ → (ℕ → Gate) → (ℕ → Spin) → Spin → Spin
  | 0, _, _, v => v
  | n+1, g, h, v => walk n g h (transform n (g n) v * h n)

end Katznelson.Palette
end
