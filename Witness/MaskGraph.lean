module
public import Witness.Leaf
/-! Use the finite binary collision theorem rather than Lovász's theorem. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset Filter

theorem mask_graphs : Graphs gauge := by
  classical
  intro v δ hd C _ _
  let _ := Fintype.ofFinite C
  let K := Fintype.card C
  let r := 3*K
  obtain ⟨t,ht⟩ := v.property
  have hlim : Tendsto (fun n => (r : ℝ) * price n) atTop (nhds 0) := by
    simpa [price] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num)
        (show (1:ℝ)/2 < 1 by norm_num)).const_mul (r : ℝ)
  have hwidth : Tendsto width atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 64 by decide)
  obtain ⟨d,hv,hr,hs⟩ := ((eventually_ge_atTop t).and
    ((hwidth.eventually (eventually_gt_atTop r)).and
     (hlim.eventually (gt_mem_nhds hd)))).exists
  let m := Fintype.card (Word d)
  let e : Word d ≃ Fin m := Fintype.equivFin _
  let w := fun j : ℕ => if h : j < m then snip v (e.symm ⟨j,h⟩) else 0
  have hw (x : Word d) : w (e x).val = snip v x := by simp [w,(e x).isLt]
  refine ⟨m,w,?_⟩
  intro c
  let colors := fun x : Word d => Fintype.equivFin C (c (e x).val)
  have hK : 0 < K := Fintype.card_pos
  have hb : 3 * (K * (2 - 1)) / 2 ≤ r := by unfold r; omega
  obtain ⟨x,y,hxy,he⟩ := Katznelson.Hamming.collision hK hb (1 : ZMod 2) colors
  have hc := (Fintype.equivFin C).injective he
  have hne : (e x).val ≠ (e y).val := by
    intro eq
    obtain rfl := e.injective (Fin.ext eq)
    have ha : width d ≤ r := by simpa [Katznelson.Hamming.arc,Cell] using hxy
    exact Nat.not_le_of_lt hr ha
  have ho := gauge.mono (snip_ok (ht.mono hv) hxy) (le_of_lt hs)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_,_,h,(e y).isLt.le,hc,by rw [hw,hw]; exact ho⟩
  · exact ⟨_,_,h,(e x).isLt.le,hc.symm,by rw [hw,hw,mask_sub_comm (snip v x)]; exact ho⟩

theorem rich_masks : ∃ l : ℕ → Mask, Rich gauge l := by
  obtain ⟨l,hl⟩ := schedule (α := Mask)
  refine ⟨l,?_⟩
  intro v δ hd s
  obtain ⟨m,hm⟩ := exists_nat_subset_range s
  obtain ⟨i,hi,hv⟩ := hl v m
  refine ⟨i,fun h => (not_lt.mpr hi.le) (mem_range.mp (hm h)),?_⟩
  rw [hv,sub_self]
  exact gauge.mono gauge.zero hd.le
end Witness
