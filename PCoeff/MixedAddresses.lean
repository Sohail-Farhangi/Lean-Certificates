module

public import PCoeff.MixedFrame

/-! # Retained checkpoint tests and the finite sets of possible addresses -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge PMix.Tree Finset
open scoped Classical Matrix
namespace PMix.Window.Mixed

variable {k : ℕ} {ι : Type*} [Fintype ι] {P : Trials ι} {A : ι → Square k} {δ : ℝ}

structure Run (Q : Harness P A δ) where
  h : Row k
  S : Set ℝ
  r : ℕ
  N : ℕ
  J : Finset ℕ
  seed : Q.Seed h S r
  delay : ∀ i, 0 < i → i < N → i ∉ J → r ≤ Q.m*i

namespace Run
variable {Q : Harness P A δ} (E : Run Q)

def row (w : List ι) := E.h ᵥ* multiply A w

def fit (w : List ι) (t : ℝ) : Prop :=
  t ∈ E.S ∧ ∀ i, 0 < i → i < E.N → i ∉ E.J → Q.m*i ≤ w.length →
    ∃ z, Grid z ∧ close Q.η t (E.row (w.take (Q.m*i))) z

def addresses (w : List ι) : Finset (Row k) :=
  (gridBox (0 : Row k) (Q.K * Q.B^w.length)).filter fun z ↦
    Grid z ∧ ∃ t, E.fit w t ∧ close Q.η t (E.row w) z

theorem dir (w : List ι) : Direction δ (E.row w) :=
  E.seed.1.image (Q.adm w)

theorem row_append (w u : List ι) : E.row (w ++ u) = E.row w ᵥ* multiply A u := by
  rw [row,row,multiply_append,vecMul_vecMul]

variable {w u : List ι} {t : ℝ} {z : Row k}

theorem norm_le (hs : t ∈ E.S) (hc : close Q.η t (E.row w) z) :
    ‖z‖ ≤ Q.K * Q.B^w.length := by
  have hu := Q.stretch w
  have ha : ‖t • E.row w‖ ≤ Q.B^w.length * ‖t • E.h‖ := by
    rw [row,← smul_vecMul]
    exact hu.upper _
  calc
    _ ≤ ‖z - t • E.row w‖ + ‖t • E.row w‖ := norm_le_norm_sub_add _ _
    _ ≤ Q.B^w.length + Q.B^w.length * ‖t • E.h‖ :=
      add_le_add (le_trans hc (Q.small.trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans hu.one))) ha
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (E.seed.2.1 t hs) hu.pos.le]

theorem mem_address :
    z ∈ E.addresses w ↔ Grid z ∧ ∃ t, E.fit w t ∧ close Q.η t (E.row w) z := by
  rw [addresses,mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨hz,t,ht,hc⟩
  exact mem_gridBox (hz.sub (grid_zero k)) (by rw [sub_zero];exact E.norm_le ht.1 hc)

theorem earlier (ht : E.fit (w ++ u) t) : E.fit w t := by
  refine ⟨ht.1,fun i hi hl hg hw ↦ ?_⟩
  have he := ht.2 i hi hl hg (hw.trans (by simp))
  rwa [List.take_append_of_le_length hw] at he

end Run
end PMix.Window.Mixed
