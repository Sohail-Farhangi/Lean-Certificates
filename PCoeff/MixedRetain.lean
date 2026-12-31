module

public import PCoeff.MixedAddresses

/-! # Linking address sets in a fixed sparse pattern -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge PMix.Tree Finset
open scoped Matrix
namespace PMix.Window.Mixed.Run

variable {k : ℕ} {ι : Type*} [Fintype ι] {P : Trials ι} {A : ι → Square k}
  {δ : ℝ} {Q : Harness P A δ} (E : Run Q)
  {w u : List ι} {t : ℝ} {z : Row k} {i : ℕ}

def retained (i : ℕ) : Prop := 0 < i ∧ i < E.N ∧ i ∉ E.J

theorem witness (hi : E.retained i) (hw : w.length = Q.m*i) (ht : E.fit w t) :
    ∃ z ∈ E.addresses w, close Q.η t (E.row w) z := by
  have he := ht.2 i hi.1 hi.2.1 hi.2.2 hw.ge
  rw [← hw,List.take_length] at he
  obtain ⟨z,hz,hc⟩ := he
  exact ⟨z,E.mem_address.mpr ⟨hz,t,ht,hc⟩,hc⟩

theorem link (hi : E.retained i) (hw : w.length = Q.m*i) (u : List ι) :
    Linked Q.η (E.row w) (multiply A u) (E.addresses w) (E.addresses (w ++ u)) := by
  intro v hv
  obtain ⟨hg,t,ht,hc⟩ := E.mem_address.mp hv
  obtain ⟨z,hz,h⟩ := E.witness hi hw (E.earlier ht)
  rw [E.row_append] at hc
  exact ⟨z,hz,hg,t,h,hc⟩

theorem initial (hi : E.retained i) (hw : w.length = Q.m*i) (hz : z ∈ E.addresses w) :
    Grid z ∧ ‖z-0‖ ≤ Q.K * Q.B^w.length ∧
    1 ≤ Q.K * Q.B^w.length * altitude (E.row w) z := by
  obtain ⟨hg,t,ht,hc⟩ := E.mem_address.mp hz
  have hd := E.delay i hi.1 hi.2.1 hi.2.2
  rw [sub_zero]
  exact ⟨hg,E.norm_le ht.1 hc,E.seed.2.2 w (hd.trans_eq hw.symm) t ht.1 z hg hc⟩

theorem addr_pos (hi : E.retained i) (hw : w.length = Q.m*i) (hz : z ∈ E.addresses w) :
    0 < altitude (E.row w) z :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (E.initial hi hw hz).2.2)
    (mul_nonneg (zero_le_one.trans Q.K_one) (Q.stretch w).pos.le)

def pile (w : List ι) := ∑ z ∈ E.addresses w, cost Q.θ (E.row w) z

theorem pile_nonneg (w : List ι) : 0 ≤ E.pile w :=
  sum_nonneg fun z _ ↦ (E.dir w).cost_nonneg _ z

theorem fit_one (hi : E.retained i) (hw : w.length = Q.m*i) (ht : E.fit w t) :
    1 ≤ E.pile w := by
  obtain ⟨z,hz,hc⟩ := E.witness hi hw ht
  exact (one_le_cost (E.dir w) Q.theta.le hc Q.small (E.addr_pos hi hw hz)).trans
    (single_le_sum (fun v _ ↦ (E.dir w).cost_nonneg _ v) hz)

theorem pile_start (hi : E.retained i) (hw : w.length = Q.m*i) :
    E.pile w ≤ Real.exp (Q.C * i) := by
  have hp : 0 < w.length := hw.symm ▸ Nat.mul_pos Q.block hi.1
  have he := bill_sum Q.theta.le Q.base_one Q.K_one hp zero_lt_one
    (grid_zero k) (s := E.addresses w) (fun _ hz ↦ E.initial hi hw hz)
  rw [Real.one_rpow,one_mul,hw,Nat.cast_mul,← mul_assoc (bill _ _ _ _)] at he
  exact he

end PMix.Window.Mixed.Run
