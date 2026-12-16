module
public import Katznelson.ProbeArray

/-! A smoothed status is a capped lower envelope. Only words of length at most six times the taper scale are needed to realize uncapped minima. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s R L : ℕ} {q : Axis r m → ℕ}
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {u : Y → Grid q} {a : I → Y} {A J : ℕ}

def field (A : ℕ) (u : Y → Grid q) (x : Grid q) (y : Y) :=
  (A:ℂ)⁻¹ • array (x+u y)

def charge (A J : ℕ) (u : Y → Grid q) (a : I → Y) (x : Grid q) (y : Y) (v : I → ℤ) :=
  ‖field A u x (y+span v a)‖ + length v / (J:ℝ)

theorem cheapest (A J : ℕ) (u : Y → Grid q) (a : I → Y) (x : Grid q) (y : Y) :
    ∃ v, ∀ w, length w ≤ 6*J → charge A J u a x y v ≤ charge A J u a x y w := by
  let f (w : Fin (6*J) → Symbol I) := charge A J u a x y (read w)
  obtain ⟨w,_,hw⟩ := exists_min_image univ f univ_nonempty
  refine ⟨read w,fun v hv => ?_⟩
  obtain ⟨b,rfl⟩ := short_word hv
  exact hw b (mem_univ _)

def status (A J : ℕ) (u : Y → Grid q) (a : I → Y) (x : Grid q) (y : Y) :=
  min 6 (charge A J u a x y (cheapest A J u a x y).choose)

variable {x x' : Grid q} {y : Y}

theorem status_mem : status A J u a x y ∈ Set.Icc (0:ℝ) 6 := by
  refine ⟨?_,min_le_left _ _⟩
  unfold status charge
  positivity

theorem realizes (h : status A J u a x y < 6) :
    ∃ v, status A J u a x y = charge A J u a x y v := by
  unfold status at h ⊢
  exact ⟨_,min_eq_right (by grind)⟩

theorem status_le (hJ : 0 < J) (v : I → ℤ) :
    status A J u a x y ≤ charge A J u a x y v := by
  by_cases hv : length v ≤ 6*J
  · exact (min_le_right _ _).trans ((cheapest A J u a x y).choose_spec _ hv)
  apply status_mem.2.trans
  exact le_add_of_nonneg_of_le (norm_nonneg _) ((le_div_iff₀ (by positivity : (0:ℝ) < J)).mpr
    (by exact_mod_cast (le_of_not_ge hv)))

theorem capped (hJ : 0 < J) : status A J u a x y ≤ ‖field A u x y‖ := by
  simpa [charge,span] using status_le (u:=u) (a:=a) (A:=A) (x:=x) (y:=y) hJ 0

end Katznelson.Probes
end
