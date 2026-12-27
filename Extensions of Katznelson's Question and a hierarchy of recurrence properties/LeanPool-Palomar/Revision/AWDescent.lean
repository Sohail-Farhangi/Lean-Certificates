module
public import Revision.AWCluster

/-! Termination of Walsh reductions for abelian polynomial systems. The fixed zero column is not an admissible pivot. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh
variable {F G : Set Col} {p q a : Col} {d : ℕ}

def Small (d : ℕ) (F : Set Col) := ∀ a ∈ F, Near d a 0

theorem Next.small (h : Next F p G) (hs : Small (d+1) F) (hp : p ∈ F) :
    Small (d+1) G := by
  intro x hx
  obtain ⟨y,hy,_,he⟩ := h _ hx
  exact ((he d ((hs _ hy).trans (hs _ hp).symm)).up (Nat.le_succ d)).trans (hs _ hy).push

def high (d : ℕ) (F : Set Col) := {x ∈ F | ¬ Near d x 0}

theorem Next.high (h : Next F p G) (hs : Small (d+1) F) (hp : p ∈ F) :
    Next (high d F) p (high d G) := by
  rintro x ⟨hx,hx'⟩
  obtain ⟨y,hy,hy',he⟩ := h _ hx
  exact ⟨y,⟨hy,fun ho => hx' ((he d ((hs _ hy).trans (hs _ hp).symm)).trans ho.push)⟩,hy',he⟩

theorem descent {R : Set (Set Col)}
    (hn : ∀ Q ∈ R, Q.Finite ∧ (∀ a ∈ Q, Normal a) ∧ ∃ p ∈ Q, p ≠ 0)
    (step : ∀ Q ∈ R, ∀ p ∈ Q, p ≠ 0 → ∃ T ∈ R, Next Q p T)
    (hf : F ∈ R) (hd : Small d F) : False := by
  classical
  have ex : ∃ k, ∃ Q ∈ R, Small k Q := ⟨d,F,hf,hd⟩
  generalize he : Nat.find ex = k
  have hh := Nat.find_spec ex
  rw [he] at hh
  obtain ⟨Q,hQ,hk⟩ := hh
  cases k with
  | zero =>
    obtain ⟨_,ho,p,hp,hp'⟩ := hn Q hQ
    exact hp' (equal (ho _ hp) (by intro x; simp) (hk _ hp))
  | succ k =>
    let T : Family := {U | ∃ A ∈ R, Small (k+1) A ∧ U = high k A}
    apply no_cluster (k+1) T
    refine ⟨⟨_,Q,hQ,hk,rfl⟩,?_⟩
    rintro _ ⟨A,hA,hs,rfl⟩
    obtain ⟨hf',ho,_⟩ := hn A hA
    have hit : (high k A).Nonempty := by
      by_contra hc
      have hm : Small k A := fun x hx => Classical.byContradiction fun hx' => hc ⟨x,hx,hx'⟩
      exact (Nat.not_succ_le_self k) (he.symm.trans_le (Nat.find_min' ex ⟨A,hA,hm⟩))
    refine ⟨hit,hf'.subset fun _ h => h.1,fun _ h => ho _ h.1,
      fun _ h _ h' => (hs _ h.1).trans (hs _ h'.1).symm,?_⟩
    intro p hp
    have hp' : p ≠ 0 := by
      intro eq
      exact hp.2 (by rw [eq]; exact Near.refl _ _)
    obtain ⟨B,hB,h⟩ := step A hA p hp.1 hp'
    exact ⟨high k B,⟨B,hB,h.small hs hp.1,rfl⟩,h.high hs hp.1⟩

end Walsh

end Katznelson.Lifting.Averaging
end
