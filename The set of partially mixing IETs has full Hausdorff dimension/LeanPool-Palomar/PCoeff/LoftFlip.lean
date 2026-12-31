module

public import PCoeff.LoftMirror
public import PCoeff.PrismReversal

/-! # The two prefix values of a reversed diagram -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open PMix.Window PMix.Fixed.Absolute.Frame Matrix
variable {w : Fin k} {A : Matrix (Fin k) (Fin k) ℝ}

namespace Reflected
variable {L R : List (Fin k)} {j : Fin k}


theorem flip (hn : L.Nodup) (hi : i ∈ L) (x : Fin k → ℝ) :
    position L x i + x i + position L.reverse x i = spanLen L x := by
  obtain ⟨U,V,rfl,hU⟩ := List.eq_append_cons_of_mem hi
  have hv : i ∉ V.reverse := by
    simpa using (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  rw [position_at _ _ hU,List.reverse_append,List.reverse_cons,
    List.append_assoc,List.singleton_append,position_at _ _ hv,spanLen_append]
  simp [spanLen,add_assoc]

theorem step (hp : p.Valid) (hr : p.bottom = p.top.reverse)
    (hv : Suspend.height p v = 0) (i : Fin k) :
    position p.top v i + v i + position p.top v i = ∑ j, v j := by
  have ht := flip hp.1 (hp.2.2 i).1 v
  rw [← hr,spanLen_full hp.1 (fun j ↦ (hp.2.2 j).1)] at ht
  have he := congrFun hv i
  rw [height_eq,Suspend.up,dn,Pi.zero_apply] at he
  linarith

theorem shades (hn : L.Nodup) (hi : i ∈ L) (ht : t = 0 ∨ t = s)
    (hv : ∀ j ∈ L, t + position L v j + v j + (t + position L v j) = s) :
    t + position L v i = 0 ∨ t + position L v i = s := by
  induction L generalizing t with
  | nil => contradiction
  | cons j L ih =>
    obtain ⟨h₀,hn⟩ := List.nodup_cons.mp hn
    have h₁ := hv j List.mem_cons_self
    simp only [position,↓reduceIte,add_zero] at h₁
    rcases List.mem_cons.mp hi with rfl|hi
    · simpa only [position,↓reduceIte,add_zero] using ht
    have hij : i ≠ j := fun h ↦ h₀ (h ▸ hi)
    rw [position,ite_eq_right hij,← add_assoc]
    apply ih hn hi
    · rcases ht with ht|ht
      · right; linarith
      left; linarith
    intro l hl
    have h₂ := hv l (List.mem_cons_of_mem _ hl)
    have hlj : l ≠ j := fun h ↦ h₀ (h ▸ hl)
    rw [position,ite_eq_right hlj] at h₂
    linarith

theorem either_val (hp : p.Valid) (hr : p.bottom = p.top.reverse)
    (hv : Suspend.height p v = 0) (i : Fin k) :
    position p.top v i = 0 ∨ position p.top v i = ∑ j, v j := by
  simpa only [zero_add] using shades (t:=0) (s:=∑ j, v j) (v:=v)
    hp.1 (hp.2.2 i).1 (Or.inl rfl) (fun j _ ↦ by simpa using step hp hr hv j)

end Reflected
end Loft
end Relay
end RankBand
end PMix.Fixed
