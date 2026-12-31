module

public import PMix.Retain
public import PMix.TrialsSplit

/-! # Ordinary and exceptional transitions for the total weight of a prefix -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge PMix.Tree Finset
open scoped Matrix
namespace PMix.Window.Check

variable {k : ℕ} {ι : Type*} [Fintype ι] {P : Dictionary ι} {A : ι → Square k}
  {δ : ℝ} {Q : Frame P A δ} (E : Check Q)
  {w u : List ι} {i l : ℕ}

theorem pile_gap (hi : E.retained i) (hw : w.length = Q.m*i)
    (hl : 0 < l) (hu : u.length = Q.m*l) :
    E.pile (w ++ u) ≤ E.pile w * Real.exp (Q.C * l) := by
  have hp : 0 < u.length := by rw [hu]; exact Nat.mul_pos Q.block hl
  have he := (E.link hi hw u).gap (E.dir w) (Q.adm u) (Q.stretch u) (Q.lattice u)
    (fun _ hz ↦ ⟨(E.mem_address.mp hz).1,E.addr_pos hi hw hz⟩)
    Q.theta.le Q.base_one Q.floor Q.factor hp Q.pull (Q.small.trans (by norm_num))
  rw [← E.row_append,hu,Nat.cast_mul,← mul_assoc (bill _ _ _ _)] at he
  exact he

theorem pile_free (hi : E.retained i) (hw : w.length = Q.m*i) (j : ℕ) :
    P.iid.ev j Q.m (fun v ↦ E.pile (w ++ v)) ≤ E.pile w * Real.exp (-Q.q) := by
  let f (z : Row k) (v : List ι) :=
    cost Q.θ (E.row w ᵥ* multiply A v) (z ᵥ* multiply A v)
  have he (v : List ι) (hv : v.length = Q.m) :
      E.pile (w ++ v) ≤ ∑ z ∈ E.addresses w, f z v := by
    have ht := (E.link hi hw v).short (E.dir w) (Q.adm v) (Q.stretch v) (Q.lattice v)
      (fun _ hz ↦ (E.mem_address.mp hz).1) (by rw [hv];exact Q.exact_step) Q.θ
    rw [pile,E.row_append]
    exact ht
  apply (P.iid.mono he).trans
  rw [P.iid.ev_sum,pile,sum_mul]
  apply sum_le_sum
  intro z hz
  exact Q.free _ z (E.dir w) (E.addr_pos hi hw hz) j

end PMix.Window.Check
