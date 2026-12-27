module
public import Revision.DGPanel
public import Revision.DGMatrix
public import Revision.DGLight

/-! Represent both input channels by finite cyclic labels; no continuity of the choice of label is assumed. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin


variable {M s : ℕ} (A : Kit M s)
namespace Kit

abbrev Input (M : ℕ) := (Fin M → Spin) × (Fin M → Spin)

def mote (x : Input M) (c : Rows.Cell) (l : Fin M) :=
  min (weight A.S (x.1 l) c.1) (weight A.S (x.2 l) c.2)

def addr (x : Input M) (c : Rows.Cell) (l : Fin M) : A.Row := fun i =>
  if i = 0 then (tag A.S (x.1 l) c.1 : ℤ) else (tag A.S (x.2 l) c.2 : ℤ)

def draw (x : Input M) : A.H.Board64 where
  p := fun c => {
    v := fun _ => A.addr x c
    w := fun b => if b then A.mote x c else fun _ => 1
    bounds := fun b l => by
      cases b
      · simp
      exact ⟨le_min (((peaked A.S (x.1 l)).1 c.1).1) (((peaked A.S (x.2 l)).1 c.2).1),
        (min_le_left _ _).trans (((peaked A.S (x.1 l)).1 c.1).2)⟩
    cover := fun _ => ⟨false,rfl⟩ }
  cover := fun l => by
    obtain ⟨a,ha⟩ := (peaked A.S (x.1 l)).2
    obtain ⟨b,hb⟩ := (peaked A.S (x.2 l)).2
    exact ⟨(a,b),show A.mote x (a,b) l = 1 by simp [mote,ha,hb]⟩

def advance (u v : ℤ) : A.Row := fun i => if i = 0 then (u : ℤ) else (v : ℤ)

theorem compare :
    ∃ δ > (0:ℝ), ∀ x y : Input M, ∀ u v : ℤ, |u| ≤ 1 → |v| ≤ 1 →
    ∀ l : Fin M, dist (y.1 l) (twist A.S.P u*x.1 l) < δ →
    dist (y.2 l) (twist A.S.P v*x.2 l) < δ →
    ∀ c, Rows.Coupled (A.addr x c l + A.advance u v) (A.addr y c l)
      (A.mote x c l) (A.mote y c l) (Rows.grain M) := by
  have hp := A.big
  obtain ⟨δ,hδ,hd⟩ := light_test A.S (by unfold Rows.grain; positivity)
  refine ⟨δ,hδ,fun x y u v hu hv l h₁ h₂ c => ?_⟩
  obtain ⟨ha,hb⟩ := hd _ _ _ hu h₁ c.1
  obtain ⟨hc,hf⟩ := hd _ _ _ hv h₂ c.2
  have hm : |A.mote x c l - A.mote y c l| ≤ Rows.grain M := by
    rw [abs_sub_comm]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le ha hc)
  refine ⟨hm,fun h => ?_⟩
  rw [abs_le] at hm
  by_cases hx : 0 < A.mote x c l
  · by_cases hy : 0 < A.mote y c l
    · exfalso
      apply h
      have ha' := hb (lt_min_iff.mp hx).1 (lt_min_iff.mp hy).1
      have hc' := hf (lt_min_iff.mp hx).2 (lt_min_iff.mp hy).2
      funext i
      simp only [Pi.add_apply,addr,advance,ha',hc',Int.cast_add]
      split <;> rfl
    constructor <;> linarith
  have hg : 0 ≤ Rows.grain M := by unfold Rows.grain; positivity
  constructor <;> linarith

end Kit

end Katznelson.DualGraph
end
