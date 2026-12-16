module
public import Katznelson.CubeDescent

@[expose] public section
noncomputable section
namespace Katznelson.Cubical
open Finset Hamming

variable {r : ℕ}

theorem on_sphere {x : Space r} (h : Wall r x) :
    x ∈ Metric.sphere (0:Space r) 1 := by
  rw [Metric.mem_sphere,dist_zero_right]
  obtain ⟨i,hi⟩ := h.2.1
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => by simpa using h.1 j)
  by_contra! hh
  have := (pi_norm_lt_iff one_pos).mp hh i
  simp [hi] at this

/-- A cubical Borsuk--Ulam argument, deduced from the same cyclic
descent used for the Hamming bound. -/
theorem odd_zero (f : Space r → Fin r → ℝ) (ho : ∀ x, f (-x) = -f x)
    (hc : ContinuousOn f (Metric.sphere (0:Space r) 1)) :
    ∃ x ∈ Metric.sphere (0:Space r) 1, f x = 0 := by
  have h1 : Wall (r := r) r (fun _ => 1) :=
    ⟨fun _ => by norm_num,⟨0,by norm_num⟩,fun j hj => by omega⟩
  have hs := isCompact_sphere (0:Space r) 1
  obtain ⟨x,hx,hm⟩ := hs.exists_isMinOn ⟨_,on_sphere h1⟩ hc.norm
  by_contra! hn
  let a := ‖f x‖
  have ha : 0 < a := norm_pos_iff.mpr (hn x hx)
  have hp (y) (hy : Wall r y) : ∃ i, a ≤ |f y i| := by
    by_contra! hh
    exact (hm (on_sphere hy)).not_gt ((pi_norm_lt_iff ha).mpr fun i => by simpa using hh i)
  obtain ⟨i,_⟩ := hp _ h1
  have hr : 0 < r := by have := i.isLt; omega
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp (hs.uniformContinuousOn_of_continuous hc) a ha
  let ε := δ / 2 / r
  have he : 0 < ε := by unfold ε; positivity
  apply impossible hr he ho hp
  intro l hl j hpos hneg
  obtain ⟨u,hu',h1'⟩ := hpos
  obtain ⟨v,hv',h2'⟩ := hneg
  have hh := hl le_rfl
  have hd : dist u v < δ := by
    apply lt_of_le_of_lt (b := r * ε)
    · exact (dist_pi_le_iff (by positivity)).mpr fun k => by
        rw [Real.dist_eq]
        exact hh.2 _ hu' _ hv' k
    unfold ε
    field_simp
    linarith
  have hg := (dist_le_pi_dist (f u) (f v) j).trans_lt
    (hu u (on_sphere (hh.1 u hu')) v (on_sphere (hh.1 v hv')) hd)
  rw [Real.dist_eq,abs_lt] at hg
  linarith

end Katznelson.Cubical
end
