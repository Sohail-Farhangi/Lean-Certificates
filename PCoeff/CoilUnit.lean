module

public import PCoeff.CoilRealm

/-! # A matched singleton would give a pair of identical height functions -/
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


theorem no_unit (hs : Solitary r) (h : Realm r a b (A ++ i :: C) (B ++ i :: D))
    (he : A.Perm B) : False := by
  obtain ⟨p,hr,hp⟩ := h
  have hq := turnT (A:=a::(A++i::C)) (B:=[]) (C:=B++[i]) (D:=D++[a]) (w:=b) hp.1
    hp.2.2.1 (by simpa using hp.2.2.2)
  let q : Rows (Fin k) := ⟨a::((A++i::C)++[b]), b::(D++a::(B++[i]))⟩
  have h₀ : Reach p q := by simpa [q] using hq
  have hv := h₀.valid hp.1
  apply (hp.mid (i:=i) (by simp)).1
  apply hs q (chain hr h₀)
  intro z
  have ht : q.top = (a::A) ++ i :: (C++[b]) := by simp [q]
  have hb : q.bottom = (b::D) ++ a :: (B++[i]) := rfl
  have hi : q.bottom = ((b::D) ++ a :: B) ++ [i] := by simp [q]
  have hl : position q.bottom z a = spanLen (b::D) z := by
    rw [hb]; exact suffix_position (hb ▸ hv.2.1) _
  have hu : position q.top z a = 0 := by simp [q,position]
  simp only [height_eq,Suspend.up,dn,hu,hl]
  rw [ht,hi,suffix_position (ht ▸ hv.1),suffix_position (hi ▸ hv.2.1),spanLen_append]
  simp only [spanLen,List.map_cons,List.sum_cons,(he.map z).sum_eq]
  ring

end Coil
end Hinge
end Prism
end PMix.Fixed
