module
public import Revision.DGDraw
public import Revision.DGRoute

/-! Decompose a simultaneous move into two shifts, a perturbation, and at most one replacement per exceptional row. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin


variable {M s : ℕ} (A : Kit M s)
namespace Kit
open Rows

theorem plain (x : Input M) {u v : ℤ} (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    ∃ n ≤ 2, ∃ p, A.H.Run n (A.draw x) p u v ∧
    ∀ c l, (p.p c).v true l = A.addr x c l + A.advance u v ∧
      (p.p c).w true l = A.mote x c l := by
  let a := A.draw x
  have h₀ := (A.H.push_link a 0).toRun
  have h₁ := (A.H.push_link a 1).toRun
  have h₂ := h₀.trans (A.H.push_link (A.H.pushed a 0) 1).toRun
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact ⟨0,by decide,a,.refl _,fun c l => ⟨by rw [show A.advance 0 0 = 0 by funext i; simp [advance],add_zero]; rfl,rfl⟩⟩
  · refine ⟨1,by decide,_,h₁,fun c l => ⟨?_,rfl⟩⟩
    change A.addr x c l + A.kick 1 = _
    congr 1
    funext i
    fin_cases i <;> simp [kick,advance,lead]
  · refine ⟨1,by decide,_,h₀,fun c l => ⟨?_,rfl⟩⟩
    change A.addr x c l + A.kick 0 = _
    congr 1
    funext i
    fin_cases i <;> simp [kick,advance,lead]
  · refine ⟨2,by decide,_,h₂,fun c l => ⟨?_,rfl⟩⟩
    change A.addr x c l + A.kick 0 + A.kick 1 = _
    rw [add_assoc]
    congr 1
    funext i
    fin_cases i <;> simp [kick,advance,lead]

theorem transport :
    ∃ δ > (0:ℝ), ∀ (x y : Input M) (u v : ℤ), (u = 0 ∨ u = 1) → (v = 0 ∨ v = 1) →
      ∀ D : Finset (Fin M), (∀ l ∉ D, dist (y.1 l) (twist A.S.P u*x.1 l) < δ ∧
        dist (y.2 l) (twist A.S.P v*x.2 l) < δ) →
      ∃ k ≤ D.card + 3, A.H.Run k (A.draw x) (A.draw y) u v := by
  obtain ⟨δ,hδ,hd⟩ := A.compare
  refine ⟨δ,hδ,fun x y u v hu hv D h => ?_⟩
  obtain ⟨k,hk,p,hr,hp⟩ := A.plain x hu hv
  let a := A.H.splice p (A.draw y) D
  have hb := A.big
  have hl : A.H.Link p a none := by
    intro c
    refine ⟨⟨0,by omega⟩,fun b l _ => ?_⟩
    cases b
    · simp [dummy,Coupled,grain]; positivity
    by_cases hx : l ∈ D
    · simp [a,splice,dummy,Coupled,hx,grain]; positivity
    have hz := hd x y u v (by rcases hu with rfl|rfl <;> norm_num)
      (by rcases hv with rfl|rfl <;> norm_num) l (h l hx).1 (h l hx).2 c
    simp only [dummy,a,splice,hx,↓reduceIte,(hp c l).1,(hp c l).2]
    exact hz
  have h' := hr.trans (hl.toRun.trans (A.H.spliced p (A.draw y) D))
  exact ⟨_,show k+(1+D.card) ≤ D.card+3 by omega,by simpa [lead,later] using h'⟩

end Kit

end Katznelson.DualGraph
end
