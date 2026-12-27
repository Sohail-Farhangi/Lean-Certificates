module
public import Revision.DGQuota
public import Revision.DGSync
public import Revision.DGWheel
public import Revision.DGGrid
public import Revision.DGSmooth

/-! Backward choice of sizes for the two high graphs. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin
open CentralShift
open scoped Matrix.Norms.L2Operator


variable {m n q : ℕ} {κ : ℝ} {O : Head m κ} {I : Plan O n}

structure Axes (I : Plan O n) (q Z : ℕ) where
  F : I.Family
  Q : Fin n → ℕ
  G : ∀ i, Grid (F.A i).M (F.A i).p (F.d i) (Q i) (F.A i).δ
  rich : ∀ i, Z ^ Fintype.card (Later (fun j => (G j).V) i) ≤ Q i ∧
      q ^ Fintype.card (Later (fun j => (G j).V) i) ≤ Q i

theorem axes (I : Plan O n) (q Z : ℕ) : Nonempty (Axes I q Z) := by
  let d (k : ℕ) := 3*(k+2)
  let P (k : ℕ) : I.Unit (d k) :=
    Classical.choice (panel_exists I.block.order _ _ _ I.block.pos I.T.hn)
  let G (k : ℕ) : Grid (P k).M (P k).p (d k) (k+2) (P k).δ :=
    Classical.choice (grid (P k).hp (P k).pos (by omega) le_rfl (P k).long)
  obtain ⟨Q,hQ⟩ := quota n Z q (fun k => (G k).V)
  let F : I.Family := ⟨fun i => d (Q i),fun i => P (Q i)⟩
  exact ⟨⟨F,fun i => Q i + 2,fun i => G (Q i),fun i =>
    ⟨(hQ i).1.trans (Nat.le_add_right _ _),(hQ i).2.trans (Nat.le_add_right _ _)⟩⟩⟩

variable {Z : ℕ} (A : Axes I q Z)
namespace Axes
abbrev V := ∀ i, (A.G i).V

def Both (x y : A.V) := ∀ i, (A.G i).E (x i) (y i)

theorem high₂ : High A.Both q := by
  intro c
  apply sync (G := fun i => (A.G i).E) _ c
  intro i f
  exact (A.G i).high.any (by rw [Fintype.card_fin,Fintype.card_fin]; exact (A.rich i).2) f

variable {W : Type} [Fintype W] [DecidableEq W] (E : W → W → Prop) (last : W → Fin n)

def One (x y : W × A.V) :=
  E x.1 y.1 ∧ ∃ v, (A.G (last y.1)).E (x.2 (last y.1)) v ∧
    y.2 = Function.update x.2 (last y.1) v

theorem high₁ (h : High E q) (he : Z = Fintype.card (W → Fin q)) :
    High (A.One E last) q := by
  intro c
  have hi (i) : High (A.G i).E ((Fintype.card (W → Fin q)) ^
      Fintype.card (Later (fun j => (A.G j).V) i)) :=
    fun f => (A.G i).high.any (by rw [Fintype.card_fin,← he]; exact (A.rich i).1) f
  obtain ⟨x,hx⟩ := freeze hi (fun x w => c (w,x))
  obtain ⟨u,v,hv,hc⟩ := h (fun w => c (w,x))
  obtain ⟨y,hy,ht⟩ := hx (last v)
  exact ⟨(u,x),(v,Function.update x (last v) y),⟨hv,y,hy,rfl⟩,hc.trans (congrFun ht v)⟩
end Axes

end Katznelson.DualGraph
end
