module

public import PCoeff.PointFront

/-! # Every proper nonempty alphabet has an outside predecessor -/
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


theorem exit (hp : p.Valid) (hs : ¬ Order.split p)
    (hi : i ∉ S) (he : S.Nonempty) :
    ∃ m ∈ S, ∃ F, (Prior p.top m F ∨ Prior p.bottom m F) ∧ ∃ n ∈ F, n ∉ S := by
  by_contra! hn
  obtain ⟨A,V,ht,hA⟩ := front (S:=S) (fun m _ ↦ (hp.2.2 m).1)
    (fun m hm F hF _ h ↦ hn m hm F (.inl hF) _ h)
  obtain ⟨B,W,hb,hB⟩ := front (S:=S) (fun m _ ↦ (hp.2.2 m).2)
    (fun m hm F hF _ h ↦ hn m hm F (.inr hF) _ h)
  have hu := hp.1
  have hd := hp.2.1
  rw [ht] at hu
  rw [hb] at hd
  refine hs ⟨A,B,V,W,ht,hb,?_,?_,?_,?_⟩
  · rintro rfl
    simp [← hA] at he
  · rintro rfl
    exact hi (by rw [← hA]; simpa [ht] using (hp.2.2 i).1)
  · rintro rfl
    exact hi (by rw [← hB]; simpa [hb] using (hp.2.2 i).2)
  exact (List.perm_ext_iff_of_nodup (List.nodup_append'.mp hu).1
    (List.nodup_append'.mp hd).1).mpr fun m ↦ by rw [← List.mem_toFinset,← List.mem_toFinset (l:=B),hA,hB]
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
