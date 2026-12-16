module
public import Katznelson.SwitchPrepare

/-! Small registers, high coordinates and large registers occupy three disjoint prime ranges; the same selection meets every channel condition. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

open Dials
variable (S : Setup B β K U δ)
    {N m A k : ℕ} {l : Probes.Axis S.r m → ℕ}
    (L : Scale K (3*K) S.E.s N S.J S.H S.r m A k S.T S.ε S.η S.ν S.D l)

def Setup.floor := S.J^6 + ∑ i, Fintype.card (Ringlets (slots S.q i))

theorem Setup.small_cost (hN : S.floor < N) (i : I) :
    Fintype.card (Ringlets (slots S.q i)) ≤ N := by
  let f := fun i => Fintype.card (Ringlets (slots S.q i))
  have h : f i ≤ ∑ j, f j := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact h.trans ((Nat.le_add_left _ _).trans hN.le)

theorem Setup.below (hN : S.floor < N) : S.J^6 < N :=
  (Nat.le_add_right _ _).trans_lt hN

theorem Setup.smaller (hN : S.floor < N) : S.J < N :=
  (Channels.base_power S.hJ 6 (by decide)).trans_lt (S.below hN)

include L in
theorem Setup.supply (hN : S.floor < N) (hl : Function.Injective l) (hpr : ∀ i, (l i).Prime) :
    ∃ p : Cell B → ℕ, Separate l p S.q U ∧
      ∀ i, Eligible N S.J S.H k S.T S.η S.ν (β i) (slots p i) (slots S.q i) := by
  have hm := S.smaller hN
  have hu := S.small.trans hm
  have h0 := Channels.base_power L.base 2 (by decide)
  have hh := S.cells
  obtain ⟨p,hi,hp⟩ := Channels.choices_large L.base L.long
    (show Fintype.card (Cell B) ≤ N^2 by omega)
  have hS : N ≤ (N^5)^2 := (Channels.base_power L.base 5 (by decide)).trans
    (Channels.base_power (L.base.trans (Channels.base_power L.base 5 (by decide))) _ (by decide))
  have hT : N^30 ≤ N^(20*((S.H+4*S.J)*k)) := by
    apply Nat.pow_le_pow_right (by omega)
    have h1 := Nat.le_mul_of_pos_right (S.H+4*S.J) L.pos
    have ht := S.hJ
    omega
  have hq (i) := (S.range i).2.trans_lt (S.below hN)
  have hx (j) := hS.trans_lt (L.lower j)
  have hy (i) := hT.trans_lt (hp i).2.1
  have hz (i) := (Channels.base_power L.base 30 (by decide)).trans_lt (hy i)
  refine ⟨p,⟨⟨hpr,hl,fun j => hu.trans (hx j)⟩,⟨fun i => (hp i).1,hi,
    fun i => hu.trans (hz i)⟩,S.small_primes,fun i j => (hq i).trans (hx j),
    fun i j => (L.upper i).trans_lt (hy j),fun i j => (hq i).trans (hz j)⟩,?_⟩
  exact fun i => ⟨fun j => (hp ⟨i,j⟩).2,S.small_cost hN i,S.spec i,S.pi,
    fun j => (S.range ⟨i,j⟩).1,S.rate,S.total i⟩

end Katznelson.Switches
end
