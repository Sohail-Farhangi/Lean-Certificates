module

public import PCoeff.DeckPacket

/-! # Normalizing a collection having a fixed positive amount of critical weight -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}

namespace Packet

theorem sample (G : Gauge α) {E : Set (Word α n)} {ε : ℝ} (he : 0 < ε)
    (hn : 0 < n) (h : ε < G.mass (E ∩ G.short G.cap n) G.b) :
    ∃ (η : Type) (_ : Fintype η) (F : Packet α η n),
      F.Cheap G (max G.cap (log ε⁻¹)) ∧ ∀ i, F.word i ∈ E := by
  obtain ⟨s,hs,hb⟩ := finite_witness G (right_mem_Icc.mpr G.ab.le) h
  have hp := he.trans hb
  have ht : s.Nonempty := by
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty] at hp
    exact lt_irrefl _ hp
  let B := ∑ w ∈ s, G.wt G.b w
  let Q : Dictionary s :=
    ⟨fun i ↦ G.wt G.b i.val / B,fun _ ↦ div_pos (G.wt_pos _ _) hp,by
      rw [← Finset.sum_div,Finset.sum_coe_sort s (G.wt G.b)]
      exact div_self hp.ne',⟨_,ht.choose_spec⟩⟩
  refine ⟨s,inferInstance,⟨hn,Subtype.val,Subtype.val_injective,Q⟩,?_,
    fun i ↦ (hs i.property).1⟩
  intro i
  refine ⟨?_,(show G.roof n i.val ≤ G.cap*n from (hs i.property).2).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))⟩
  change G.wt G.b i.val / B ≤ exp _ * G.wt G.b i.val
  rw [div_eq_mul_inv,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (G.wt_pos _ _).le
  apply (one_div_le_one_div_of_le he hb.le |>.trans' (le_of_eq (one_div B).symm)).trans
  rw [one_div]
  exact (log_le_iff_le_exp (inv_pos.mpr he)).mp (le_max_right _ _)

end Packet

end Deck

end PMix.Fixed
