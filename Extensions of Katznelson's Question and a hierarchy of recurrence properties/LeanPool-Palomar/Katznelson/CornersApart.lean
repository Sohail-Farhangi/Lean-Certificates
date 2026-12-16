module
public import Katznelson.Exposure

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {n M N J U P : ℕ} {s : Rates n} {b : Tape n M N J U}

theorem locate {j : Fin n} {l : Fin M} {t : Fin J} {a : Corner n (M^2)}
    (hj : j ≤ idx b t)
    (h : (pnt s b t l).1 j = (view (b.1 l)).1 j + (Rows.milestone (U+1) t : ℝ))
    (ha : weight (idx b t) (sample s b t l) a ≠ 0) :
    ∃ w : ℤ, |w| ≤ ↑(U+1:ℕ) ∧ a j =
      (⌊(view (b.1 l)).1 j⌋:ZMod (M^2)) + ((Rows.milestone (U+1) t - w:ℤ):ZMod (M^2)) := by
  have hh := prod_ne_zero_iff.mp ha j (mem_univ j)
  rw [factor,ite_eq_left hj,sample,offset,h] at hh
  obtain ⟨d,hd,he⟩ := support hh
  rw [Int.floor_add_intCast,Int.floor_add_intCast] at he
  refine ⟨-(shift b t j+d),?_,?_⟩
  · rw [abs_neg]
    have hs : |shift b t j| ≤ U := decode_bound _ _
    exact (abs_add_le _ _).trans ((add_le_add hs hd).trans (by omega))
  rw [he]
  push_cast
  ring

theorem separated (hb : Suitable s b) (hm : J*(2*(U+1)+1)+2*(U+1) < M^2)
    {l : Fin M} (hl : l ∈ free b.2.1) {a : Corner n (M^2)}
    {u v : Fin J × Fin P} (hu : weight (idx b u.1) (sample s b u.1 l) a ≠ 0)
    (hv : coeff s b v (idx b u.1,l,a,u.2) ≠ 0) : u = v := by
  obtain ⟨j,hj⟩ := hb
  simp only [coeff,ne_eq] at hv
  split_ifs at hv with hi hq
  · have hv' : weight (idx b v.1) (sample s b v.1 l) a ≠ 0 := by
      intro hc
      simp [hc] at hv
    obtain ⟨d,hd,h₁⟩ := locate (hj u.1).1 ((hj u.1).2 l hl) hu
    obtain ⟨e,he,h₂⟩ := locate (hj v.1).1 ((hj v.1).2 l hl) hv'
    exact Prod.ext (Rows.apart hm hd he (add_left_cancel (h₁.symm.trans h₂))) hq
  all_goals contradiction

end Katznelson.FiniteRotation.Table
end
