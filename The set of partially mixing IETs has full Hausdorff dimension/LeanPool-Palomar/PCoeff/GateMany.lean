module

public import PCoeff.GatePaid
public import PCoeff.GateGain
public import PCoeff.RayMany

/-! # The number of regular visits in a block is at most logarithmic in its matrix size -/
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

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

namespace Site
variable (h : Site p)

variable {D : Port p E J h.chart.val}

open Dock.Port
variable {P : Port p E J h.chart.val}

theorem spaced (C : Return.Cut p E J) (hs : Standard p) 
    (hD : h.Paid D R) (hE : h.Paid P R) (he : D.block = P.block)
    (hne : D ≠ P) (hl : D.start.length ≤ P.start.length) :
    D.price + R ≤ P.price := by
  have hh : P.start ++ P.rest = D.start ++ D.rest := by rw [← P.form,← D.form,he]
  obtain ⟨v,hv,hr⟩ := cancel_long hh hl
  have hne' : v ≠ [] := by
    intro hh'
    rw [hh',List.append_nil] at hv
    rw [hh',List.nil_append] at hr
    exact hne (Port.ext hv.symm hr (congrFun he 0))
  obtain ⟨x,_,hx,_,_,ht⟩ := hD
  obtain ⟨_,z,_,hz,h₀,_⟩ := hE
  have hw := front_between C hv he hx
  have hh' := walk_between hv
  obtain ⟨_,he'⟩ := h.last
  have hi := h.initial hh' (D.left.valid hs.1) (rear_between C hs hv hz) h₀
  obtain ⟨j,hj,hj'⟩ := must_shrink hh' hw he' hi hne'
  let U := Finset.univ.erase h.w
  obtain ⟨o,ho,hm⟩ := Finset.exists_max_image U (undo D.start x) ⟨j,by simp [U,hj]⟩
  have ho' : o ≠ h.w := (Finset.mem_erase.mp ho).1
  have ht' (n) : undo P.start x n ≤ undo D.start x o := by
    by_cases h' : n = h.w
    · subst n
      exact hj'.trans (hm j (by simp [U,hj]))
    exact (Edge.width_mono hw _).trans (hm n (by simp [U,h']))
  have hb := (ht o ho').trans (gain hh' hw D.start ht' h.w)
  rw [← hv] at hb
  have : NeZero k := C.ne
  rw [Port.price,Port.price,← Real.exp_le_exp,Real.exp_add,
    Real.exp_log (Speed.length_pos _),Real.exp_log (Speed.length_pos _),mul_comm]
  exact le_of_mul_le_mul_right hb (hw.positive o)

theorem many (C : Return.Cut p E J) (hs : Standard p) 
    (hR : 0 < R) (b : Block p E J 1) (W : Finset (Port p E J h.chart.val))
    (hh' : ∀ D ∈ W, h.Paid D R ∧ D.block = b) :
    (W.card : ℝ) * R ≤ roof 1 b + R := by
  have : NeZero k := C.ne
  apply separated_card W Port.price hR
  · exact add_nonneg (le_trans (by have := C.log_pos; positivity) (C.linear b)) hR.le
  · intro D hD
    refine ⟨D.price_nn C,?_⟩
    rw [← (hh' D hD).2,roof_poslen _ (by decide),D.form]
    exact add_le_add_left (Real.log_le_log (Speed.length_pos _) (Speed.length_mono _ _)) _
  intro D hD P hP hne
  have he := (hh' D hD).2.trans (hh' P hP).2.symm
  exact (le_total D.start.length P.start.length).imp
    (h.spaced C hs (hh' D hD).1 (hh' P hP).1 he hne)
    (h.spaced C hs (hh' P hP).1 (hh' D hD).1 he.symm hne.symm)


end Site

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
