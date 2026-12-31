module

public import PCoeff.LochWhole
public import PCoeff.FrameMinimal

/-! # An initial set contains all its predecessors -/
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
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}

namespace Loch
variable {I F Z H₀ : Finset (Fin k)} {b₀ B₀ : ℝ}

namespace Point
variable {B₁ B₂ : List (Fin k)}


def Prior (A : List (Fin k)) (m : Fin k) (F : Finset (Fin k)) : Prop :=
  ∃ B C, A = B++m::C ∧ B.toFinset = F


theorem earliest (P : Fin k → Prop) (h : ∃ m ∈ A, P m) :
    ∃ B m C, A = B++m::C ∧ P m ∧ ∀ n ∈ B, ¬ P n := by
  induction A with
  | nil => simp at h
  | cons m A ih =>
    by_cases hm : P m
    · exact ⟨[],m,A,rfl,hm,by simp⟩
    have ha : ∃ n ∈ A, P n := by
      obtain ⟨n,hn,ht⟩ := h
      exact ⟨n,(List.mem_cons.mp hn).resolve_left (by rintro rfl; contradiction),ht⟩
    obtain ⟨B,l,C,rfl,hl,hb⟩ := ih ha
    exact ⟨m::B,l,C,rfl,hl,by simpa using And.intro hm hb⟩

theorem front (h : ∀ m ∈ S, m ∈ A)
    (hs : ∀ m ∈ S, ∀ F, Prior A m F → F ⊆ S) :
    ∃ B C, A = B++C ∧ B.toFinset = S := by
  by_cases he : ∀ m ∈ A, m ∈ S
  · exact ⟨A,[],by simp,by ext m; simp only [List.mem_toFinset]; exact ⟨he m,h m⟩⟩
  push Not at he
  obtain ⟨B,n,C,rfl,hn,hb⟩ := earliest (fun m ↦ m ∉ S) he
  refine ⟨B,n::C,rfl,?_⟩
  ext m
  rw [List.mem_toFinset]
  refine ⟨fun hm ↦ not_not.mp (hb m hm),fun hm ↦ ?_⟩
  rcases List.mem_append.mp (h m hm) with ht|ht
  · exact ht
  rcases List.mem_cons.mp ht with rfl|ht
  · contradiction
  obtain ⟨D,E,rfl⟩ := List.append_of_mem ht
  exact (hn (hs _ hm (B++n::D).toFinset
    ⟨B++n::D,E,by simp,rfl⟩ (by simp : n ∈ (B++n::D).toFinset))).elim
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
