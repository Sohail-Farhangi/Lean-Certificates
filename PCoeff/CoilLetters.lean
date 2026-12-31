module

public import PCoeff.CoilLeast

/-! # The two minimal interiors use exactly the same letters -/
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

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


namespace Coil
variable {P Q X Y L R M N : List (Fin k)}

variable {n m : ℕ} {J K P₁ P₂ Q₁ Q₂ : List (Fin k)}


theorem inner_ne (h : (A ++ j :: (L ++ [i])).Nodup) (hd : d ∈ L) : d ≠ i ∧ d ≠ j := by
  obtain ⟨hm,hn⟩ := List.nodup_cons.mp (List.nodup_append.mp h).2.1
  exact ⟨fun he ↦ hn.disjoint hd (by simp [he]),fun he ↦ hm (List.mem_append_left _ (he ▸ hd))⟩

theorem inner_clean (h : (A ++ j :: (L ++ [i])).Nodup) : L.Nodup :=
  (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_append.mp h).2.1).2).1

theorem Least.perm (h : Least r a b n X Y (L.length + R.length))
    (hp : Prefix r a b n X Y (A ++ j :: (L ++ [i])) (B ++ i :: (R ++ [j]))) : L.Perm R := by
  refine (List.perm_ext_iff_of_nodup (inner_clean hp.clean.1) (inner_clean hp.clean.2)).mpr ?_
  intro d
  constructor
  · intro hd
    obtain ⟨hi,hj⟩ := inner_ne hp.clean.1 hd
    have ht := hp.perm.mem_iff.mp (show d ∈ A ++ j :: (L ++ [i]) by simp [hd])
    simp [hi,hj] at ht
    rcases ht with hB|hR
    · obtain ⟨U,V,rfl⟩ := List.append_of_mem hd
      obtain ⟨C,D,rfl⟩ := List.append_of_mem hB
      exact (h.top hp).elim
    exact hR
  · intro hd
    obtain ⟨hj,hi⟩ := inner_ne hp.clean.2 hd
    have ht := hp.perm.mem_iff.mpr (show d ∈ B ++ i :: (R ++ [j]) by simp [hd])
    simp [hi,hj] at ht
    rcases ht with hA|hL
    · obtain ⟨U,V,rfl⟩ := List.append_of_mem hd
      obtain ⟨C,D,rfl⟩ := List.append_of_mem hA
      exact (h.bot hp).elim
    exact hL

end Coil
end Hinge
end Prism
end PMix.Fixed
