module

public import PCoeff.DescentBudget

/-! # The first potential winner retains its top coordinate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

theorem retained (he : A++m::B = U++i::V) (hm : m ∉ U) (C : List (Fin k)) :
    ∃ D, A++m::C = U++i::D := by
  induction U generalizing A with
  | nil =>
    cases A with
    | nil => exact ⟨C, by rw [← (List.cons.inj he).1]⟩
    | cons a A => exact ⟨A++m::C,by rw [← (List.cons.inj he).1]; rfl⟩
  | cons o U ih =>
    cases A with
    | nil =>
      have h : m = o := (List.cons.inj he).1
      exact (hm (by simp [h])).elim
    | cons a A =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨D,hD⟩ := ih he.2 (fun h ↦ hm (List.mem_cons_of_mem _ h))
      exact ⟨D,by simp [he.1,hD]⟩

theorem Leading.back (hi : Leading S q i) (h : Step p e q) (hp : p.Valid)
    (he : e.winner ∈ S) (z : Fin k → ℝ) :
    Leading S p i ∧ Suspend.up p (e.matrix ℝ *ᵥ z) i = Suspend.up q z i := by
  obtain ⟨U,V,hu,ha⟩ := hi
  have hm : e.winner ∉ U := fun h ↦ ha _ h he
  have ht : ∃ D, p.top = U++i::D := by
    obtain ⟨σ,a,b⟩ := e
    obtain ⟨_,A,B,C,_,_,rfl,rfl⟩ := h
    cases σ
    · exact ⟨V,hu⟩
    exact retained (A:=B) (B:=b::C) hu hm (C++[b])
  obtain ⟨D,hd⟩ := ht
  refine ⟨⟨U,D,hd,ha⟩,?_⟩
  have hn := hp.1
  have hn' := (h.valid hp).1
  rw [hd] at hn
  rw [hu] at hn'
  rw [Suspend.up,Suspend.up,hd,hu,suffix_position hn,suffix_position hn']
  exact spanLen_congr (fun j hj ↦ e.mul_other z (fun h ↦ hm (h ▸ hj)))

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
