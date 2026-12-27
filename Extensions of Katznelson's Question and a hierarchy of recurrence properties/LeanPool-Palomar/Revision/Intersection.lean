module
public import Revision.Sequence

/-! The limiting minimal shift. All stage estimates are retained on its whole orbit closure. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


open NilBohr.Alweiss
def core (A : Model) : Set Ω := ⋂ i : ℤ, σ i ⁻¹' closure A.U

theorem core_closed (A : Model) : IsClosed (core A) :=
  isClosed_iInter fun i => isClosed_closure.preimage (σ.cont i)

theorem core_nonempty (A : Model) : (core A).Nonempty := by
  refine ⟨A.draw 1,mem_iInter.mpr fun i => ?_⟩
  rw [Set.mem_preimage,A.shift_row]
  exact subset_closure (A.ok _)

theorem core_inv (A : Model) : σ.Invariant (core A) := by
  intro i x hx
  refine mem_iInter.mpr fun j => ?_
  rw [Set.mem_preimage,← σ.add]
  exact mem_iInter.mp hx _

theorem core_sub {A A' : Model} {L : Finset C(Ω,ℝ)} {j : ℕ} {ε : ℝ}
    (h : A.Improves A' L j ε) : core A' ⊆ core A := by
  obtain ⟨_,_,_,_,_,hs⟩ := h
  exact fun _ hx => mem_iInter.mpr fun i =>
    subset_closure (hs (mem_iInter.mp hx i)).1.1

theorem uncore {A : Model} {x : Ω} (hx : x ∈ core A) : x ∈ closure A.U := by
  have h : σ 0 x ∈ closure A.U := mem_iInter.mp hx 0
  rwa [σ.zero] at h

structure Record (X : Set Ω) where
  nonempty : X.Nonempty
  closed : IsClosed X
  inv : σ.Invariant X
  minimal : (σ.Restricted X inv).Minimal
  gap : ∀ x ∈ X, 1 < dist (x 1) (x 0)
  D : ℕ → Set ℕ
  finite : ∀ j, (D j).Finite
  has : ∀ j, (D j).Nonempty
  late : ∀ j d, d ∈ D j → j < d
  hits : ∀ j, HitsAt (D j) (j+1) (err j)
  back : ∀ j d, d ∈ D j → ∀ x ∈ X, dist (x d) (x 1) < err j
  avg : ∀ i j, i ≤ j → ∃ p > 0, ∃ c : ℝ, ∀ x ∈ X, |average p (tests i) x - c| < 2*err j

theorem record_exists : ∃ X : Set Ω, Nonempty (Record X) := by
  obtain ⟨A,h₀,h⟩ := sequence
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
  refine ⟨X,⟨⟨hne,hc,hI,hmin,?_,D,hf,ha,hl,hh,?_,?_⟩⟩⟩
  · intro x hx
    have hv := (hall 0 x hx).1.1
    rw [h₀] at hv
    exact hv
  · intro j d hd x hx
    exact mem_iInter₂.mp (hall j x hx).1.2 d hd
  intro i j hij
  exact ⟨(A (j+1)).q,lt_of_lt_of_le (by decide : 0 < 2) (A (j+1)).large,center (A j) (tests i),
    fun x hx => mem_iInter₂.mp (hall j x hx).2 _ (in_sample hij)⟩

end Katznelson.ZeroCase
end
