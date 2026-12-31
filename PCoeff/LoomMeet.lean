module

public import PCoeff.LoomGap
public import PCoeff.LoomInj

/-! # The primitive compatibility test for an interlaced pair of paths -/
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

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}


theorem interlaced (hr : Standard r) (hs : Solitary r) (h : Reach r p)
    (hz : ∀ o, 0 < height p z o) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, P i ∈ piece p.top x (I i)) (hb : ∀ i, L i ∈ piece p.top x (J i))
    (hP : March (p.iet x) P d) (hL : March (p.iet x) L b) (hd : 0 < d) (ho : 0 < b)
    (hg : Gap P a) (hh : d < a) (hv : Vacant P (L 0) b)
    (hv' : Vacant (p.iet x ∘ P) (L 0) b) (hn : ∀ j, L j ≠ P 0-d)
    (he : ∀ i j, P i ≠ L j) (h₁ : ∃ i, P i < L 0-b) (h₂ : ∃ j, L 0 ≤ P j)
    (hk : height p (vector (List.ofFn J)) = height p (vector (List.ofFn I))) :
    vector (List.ofFn I) = vector (List.ofFn J) := by
  have hp := h.valid hr.1
  have hn' := inside_gap hp hx ha hb hP hL hd.le ho hg hh hv h₁ h₂ hk
  have hl := no_repeat hL ho.le hn'
  have ht := hg.inj (hd.trans hh)
  have hy : Function.Injective (Sum.elim P L) := by
    rintro (i|i) (j|j) hu
    · exact congrArg _ (ht hu)
    · exact (he i j hu).elim
    · exact (he j i hu.symm).elim
    exact congrArg _ (hl hu)
  have hw := silence hd (flux hp hx ha hb hP hL ho.le hv' (c:=1) (by rwa [one_smul])) hn
  have hq : Vacant P (P 0) d := by
    intro i hi
    have hm := hg i 0 (ne_of_apply_ne P hi.2.ne)
    rw [abs_of_nonpos (sub_nonpos.mpr hi.2.le)] at hm
    linarith only [hm,hi.1,hh]
  have hd' : Vacant L (L 0) b := by
    intro i hi
    exact hn' i (ne_of_apply_ne L hi.2.ne) ⟨hi.1,hi.2.le⟩
  apply equal hr hs h hz hx ha hb hy (separate hP hL hd.le ho.le hq hw hv hd')
  change row p (_ - _) = _
  rw [map_sub]
  exact sub_eq_zero.mpr hk.symm

end Thread

end Hinge

end Prism
end PMix.Fixed
