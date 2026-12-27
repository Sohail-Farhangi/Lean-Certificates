module
public import Revision.DGMoves
public import Revision.DGReduce

/-! A single array: cyclic controls in both columns; errors and dimension independent of later row-count choices. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin


variable {m D K d : ℕ} {ρ ν : ℝ}

def Span {M : ℕ} (p d : ℕ) (δ : ℝ) (x y : Fin M → Spin) (e : ℤ) :=
  ∃ F : Finset (Fin M), F.card ≤ d ∧ ∀ l ∉ F, dist (y l) (twist p e*x l) < δ

def Cross {M : ℕ} (p d : ℕ) (δ : ℝ) (x y : Kit.Input M) (e b : ℤ) :=
  (e = 0 ∨ e = 1) ∧ (b = 0 ∨ b = 1) ∧ Span p d δ x.1 y.1 e ∧ Span p d δ x.2 y.2 b

structure Panel (m D K d : ℕ) (ρ ν : ℝ) where
  M : ℕ
  long : d < M
  p : ℕ
  hp : 2 ≤ p
  δ : ℝ
  pos : 0 < δ
  data : Data (Kit.Input M) (Cross p d δ) m D K ρ ν

def Data.pull {X Y : Type} {E : X → X → ℤ → ℤ → Prop} {E' : Y → Y → ℤ → ℤ → Prop}
    (a : Data X E m D K ρ ν) (g : Y → X)
    (h : ∀ {x y e b}, E' x y e b → E (g x) (g y) e b) : Data Y E' m D K ρ ν :=
  ⟨a.dim ∘ g,fun he => a.next (h he),fun he => a.prev (h he),a.h ∘ g,
    fun he => a.drift (h he),a.lum ∘ g,fun x => a.bound (g x),fun ht => a.full ht,
    fun he => a.slow (h he),a.f ∘ g,fun he => a.turn (h he)⟩

theorem panel_exists (hm : 2 ≤ m) (D K d : ℕ) (hρ : 0 < ρ) (hν : 0 < ν) :
    Nonempty (Panel m D K d ρ ν) := by
  let C := d+d+3
  have hc : 0 < C := by unfold C; omega
  obtain ⟨P,hP,h⟩ := Rows.atlas64_exists 2 (D+K+C) (show 0 < ν/C by positivity)
  let _ : NeZero P := ⟨hP.ne'⟩
  obtain ⟨F⟩ := reducer (Rows.Output P) hm hρ
  have ht := F.pos
  obtain ⟨L,hL⟩ := exists_nat_gt (max (16*(C:ℝ)/ρ) (16*(C:ℝ)/F.tol))
  have hl : 0 < L := by exact_mod_cast (lt_trans (by positivity) hL : (0:ℝ) < L)
  have ho := F.order
  obtain ⟨M,hM,_,he⟩ := h (2*L+16*C*K+16*C) (16+d+F.s)
  obtain ⟨A⟩ := kit_exists (M := M) (s := F.s) (by omega) (by omega) (by omega)
  obtain ⟨z,hz⟩ := he F.s A.H
  have h₁ := (div_lt_iff₀ hρ).mp (max_lt_iff.mp hL).1
  have h₂ := (div_lt_iff₀ ht).mp (max_lt_iff.mp hL).2
  obtain ⟨a⟩ := engine (K := K) (D := D) A.H z F rfl hρ hν hl hc (by linarith)
    (by linarith) hz
  obtain ⟨δ,hδ,hd⟩ := A.transport
  have hp : 2 ≤ A.S.P := by have := A.large; nlinarith
  refine ⟨⟨M,by omega,A.S.P,hp,δ,hδ,a.pull A.draw ?_⟩⟩
  rintro x y e b ⟨hu,hv,⟨D₁,hx,hx'⟩,D₂,hy,hy'⟩
  obtain ⟨k,hk,hr⟩ := hd x y e b hu hv (D₁ ∪ D₂) (by
    intro l hl
    exact ⟨hx' l (fun ht => hl (mem_union_left _ ht)),hy' l (fun ht => hl (mem_union_right _ ht))⟩)
  refine ⟨by rcases hu with rfl|rfl <;> norm_num,k,?_,hr⟩
  have := card_union_le D₁ D₂
  unfold C
  omega

end Katznelson.DualGraph
end
