module
public import Revision.Intersection

/-! The compact-intersection argument with an arbitrary initial model. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Clock
open Finset Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler

theorem sequence (initial : Model) : ∃ A : ℕ → Model, A 0 = initial ∧
    ∀ j, (A j).Improves (A (j+1)) (sample j) j (err j) := by
  choose f h using fun j (a : Model) => improve a (sample j) j (err_pos j)
  let A : ℕ → Model := Nat.rec initial (fun j a => f j a)
  exact ⟨A,rfl,fun j => h j (A j)⟩

theorem build (A₀ : Model) (hg : ∀ x ∈ A₀.U, 1 < dist (x 1) (x 0)) :
    ∃ X : Set Ω, Nonempty (Record X) ∧ X ⊆ A₀.U := by
  obtain ⟨A,h₀,h⟩ := sequence A₀
  let K (i : ℕ) := core (A i)
  have hm : Antitone K := antitone_nat_of_succ_le fun i => core_sub (h i)
  have hn : (⋂ i, K i).Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
      (fun i j => ⟨max i j,hm (le_max_left _ _),hm (le_max_right _ _)⟩)
      (fun _ => core_nonempty _) (fun _ => (core_closed _).isCompact)
      (fun _ => core_closed _)
  have hi : σ.Invariant (⋂ i, K i) := fun t _ hx =>
    mem_iInter.mpr fun i => core_inv _ t (mem_iInter.mp hx i)
  obtain ⟨X,hX,hne,hc,hI,hmin⟩ :=
    System.min_inside hn (isClosed_iInter fun _ => core_closed _) hi
  choose D hf ha hl hh hs using h
  have hall (i : ℕ) (x : Ω) (hx : x ∈ X) :=
    hs i (uncore (mem_iInter.mp (hX hx) (i+1)))
  have hx₀ : X ⊆ A₀.U := by
    intro x hx
    have hv := (hall 0 x hx).1.1
    rw [h₀] at hv
    exact hv
  refine ⟨X,⟨⟨hne,hc,hI,hmin,fun x hx => hg x (hx₀ hx),D,hf,ha,hl,hh,?_,?_⟩⟩,hx₀⟩
  · intro j d hd x hx
    exact mem_iInter₂.mp (hall j x hx).1.2 d hd
  intro i j hij
  exact ⟨(A (j+1)).q,lt_of_lt_of_le (by decide : 0 < 2) (A (j+1)).large,center (A j) (tests i),
    fun x hx => mem_iInter₂.mp (hall j x hx).2 _ (in_sample hij)⟩


end Katznelson.ZeroCase.Clock
end
