module

public import PCoeff.AbsoluteStable
public import PMix.Carries

/-! # A ratio criterion allowing repeated or redundant directions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)

open PMix.Wedge

open PMix.Fixed.Order
variable {a b : Fin k} {L R : List (Fin k)}


variable {ι : Type} {A : ι → Square B.dim} {M : Square B.dim}
  {S : Set (Submodule ℝ (Blade B.dim))}

def Offers (A : ι → Square B.dim) (M : Square B.dim) :=
  ∀ i : Fin k, ∃ (a : ℝ) (l v : List ι), a ≠ 0 ∧
    multiply A l * (multiply A v)⁻¹ = M * bend B.symp (B.dir i) a * M⁻¹

variable {B}

open scoped Classical
theorem Offers.finite (h : B.Offers A M) :
    ∃ F : Finset ι, ∀ {η : Type} {D : η → Square B.dim}, Carries A F D → B.Offers D M := by
  choose a l v ha he using h
  let F := univ.biUnion fun i ↦ (l i ++ v i).toFinset
  refine ⟨F,?_⟩
  intro η D hh i
  have hm (b) (hb : b ∈ l i ++ v i) : b ∈ F :=
    mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr hb⟩
  obtain ⟨p,hp⟩ := hh.word (l := l i) fun b hb ↦ hm b (List.mem_append_left _ hb)
  obtain ⟨q,hq⟩ := hh.word (l := v i) fun b hb ↦ hm b (List.mem_append_right _ hb)
  refine ⟨a i,p,q,ha i,?_⟩
  rw [hp,hq,he]


end Frame

end Absolute

end PMix.Fixed
