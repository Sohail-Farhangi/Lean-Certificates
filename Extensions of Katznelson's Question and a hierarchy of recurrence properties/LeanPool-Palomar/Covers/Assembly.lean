module
public import Covers.Wheel
public import Covers.Rack

/-! Independent choice of finite sizes, including the delayed choice of the horizontal precision. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Palette Probes Spin FiniteRotation Switches
open scoped Real ComplexConjugate

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U M : ℕ} {δ : ℝ}

theorem chooseRack [Nonempty I] (B : I → ℕ) (β : I → ℝ) (M K U : ℕ) (δ : ℝ)
    (hm : 2 ≤ M) (hb : ∀ i, 0 < B i) (hβ : ∀ i, 0 < β i) (hδ : 0 < δ) :
    Nonempty (Rack B β M K U δ) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have : Nonempty (Cell B) := ⟨⟨i,⟨0,hb i⟩⟩⟩
  obtain ⟨E⟩ := blender (Cell B) hm (half_pos hδ)
  obtain ⟨η,hη,ht,hp⟩ := set_phase hδ E.pos
  obtain ⟨ν,hν,hr,hc⟩ := allot B hη
  obtain ⟨T,hT,hs⟩ := accuracy β hβ
  obtain ⟨J,hj,hJ,hpi,he⟩ := denominator (U + Fintype.card (Cell B)) hη
  obtain ⟨H,hH,hf⟩ := factor hν (2*((4*J:ℕ):ℝ)+2)
  let r := rows (3*K) (4*J) H
  have hr' : 0 < r := by unfold r rows; positivity
  have : Nonempty (Fin r) := ⟨⟨0,hr'⟩⟩
  obtain ⟨D⟩ := reducer (Fin r) E.order hη
  obtain ⟨ε,hε,hl,hu,hg,hx⟩ := set_horizontal E.pos hη D.pos
  have hs' := Channels.base_power hJ 2 (by decide)
  obtain ⟨q,hi,hq⟩ := fresh_primes hJ (show Fintype.card (Cell B) ≤ J^2 by omega)
  exact ⟨⟨E,η,ε,ν,J,H,r,T,D,q,hε,hl,hu,hg,ht,hp,hν,hT,hJ,hH,by omega,by omega,
    hs,rfl,hf,hc,hr,hpi,he,hx,⟨fun b => (hq b).1,hi,
      fun b => lt_trans (by omega) (hq b).2.1⟩,fun b => (hq b).2⟩⟩

open Dials
variable (S : Rack B β M K U δ)
    {N m A k : ℕ} {l : Probes.Axis S.r m → ℕ}
    (L : Scale K (3*K) S.E.s N S.J S.H S.r m A k S.T S.ε S.η S.ν S.D l)

def Rack.floor := S.J^6 + ∑ i, Fintype.card (Ringlets (slots S.q i))

theorem Rack.small_cost (hN : S.floor < N) (i : I) :
    Fintype.card (Ringlets (slots S.q i)) ≤ N := by
  let f := fun i => Fintype.card (Ringlets (slots S.q i))
  have h : f i ≤ ∑ j, f j := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact h.trans ((Nat.le_add_left _ _).trans hN.le)

theorem Rack.below (hN : S.floor < N) : S.J^6 < N :=
  (Nat.le_add_right _ _).trans_lt hN

theorem Rack.smaller (hN : S.floor < N) : S.J < N :=
  (Channels.base_power S.hJ 6 (by decide)).trans_lt (S.below hN)

include L in
theorem Rack.supply (hN : S.floor < N) (hl : Function.Injective l) (hpr : ∀ i, (l i).Prime) :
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

theorem assemble [Nonempty I] (hm : 2 ≤ M) (hK : 2 ≤ K) (hb : ∀ i, 0 < B i)
    (hβ : ∀ i, 0 < β i) (hδ : 0 < δ) :
    Nonempty (Wheel B w β M K U δ) := by
  obtain ⟨S⟩ := chooseRack B β M K U δ hm hb hβ hδ
  obtain ⟨N,m,A,k,l,hN,hi,hp,L⟩ := wide_grid S.D hK le_rfl S.count
    (by have := S.hJ; omega) S.hH S.hT S.toll S.cost S.step S.pos S.tol S.floor
  let : ∀ i, NeZero (l i) := fun i => ⟨(hp i).ne_zero⟩
  let : Nonempty (Fin (N^6)) := ⟨⟨0,L.samples_pos⟩⟩
  obtain ⟨p,sep,he⟩ := S.supply L hN hi hp
  let : ∀ j, Fact (p j).Prime := fun j => ⟨sep.big.prime _⟩
  have ht := sep.all
  refine ⟨{ X := Grid l, Y := SetOfMasks p S.q, T := Fin (N^6)
            cycle := ht.1, fresh := ht.2, mask := sep.mask, coprime := sep.different
            G := Horiz l S.D.s (3*K) (N^5), graph := L.high, loopless := L.no_loops
            cayley := ?_, N := N, lower := S.small.trans (S.smaller hN)
            E := S.E, ε := S.ε, η := S.η, pos := S.pos, le := S.le, half := S.half
            gain := S.gain, paid := S.paid, precision := S.precision
            data := fun i => Classical.choice (L.channel (he i) (w i)) }⟩
  intro x y z h
  unfold Horiz
  rwa [add_sub_add_left_eq_sub]
end Katznelson.Gears
end
