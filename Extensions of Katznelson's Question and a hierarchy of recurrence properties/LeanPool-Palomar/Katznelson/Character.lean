module
public import Katznelson.Slope

/-! The single-character bound for proper two- and three-colorings. -/
@[expose] public section
namespace Katznelson
open Increments

lemma torus_norm_lower {x a : ℝ} (hlo : a ≤ x) (hhi : x ≤ 1-a) :
    a ≤ ‖(x : Torus)‖ := by
  rw [AddCircle.norm_eq]
  generalize round ((1 : ℝ)⁻¹ * x) = z
  rcases le_or_gt z 0 with hz | hz
  · have hz' : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    linarith [le_abs_self (x - (z : ℝ) * 1)]
  · have hz' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    linarith [neg_le_abs (x - (z : ℝ) * 1)]

lemma torus_sub_integer (x : ℝ) (d : ℤ) :
    ((x - d : ℝ) : Torus) = (x : Torus) := by
  have hd : ((d : ℝ) : Torus) = 0 :=
    (AddCircle.coe_eq_zero_iff _).2 ⟨d, by simp⟩
  rw [AddCircle.coe_sub, hd, sub_zero]

theorem proper_character {R : Set ℕ} {q : ℕ} (hq : 0 < q) (hs : q ≤ 3)
    {c : ℤ → Fin q} (h : Proper R c) :
    ∃ α : Torus, ∀ n ∈ R, 0 < n → 1 / (q : ℝ) ≤ ‖n • α‖ := by
  by_cases hn : ∃ r ∈ R, 0 < r
  case neg => exact ⟨0, fun r hr hp => False.elim (hn ⟨r,hr,hp⟩)⟩
  obtain ⟨g,hg,⟨b,hb⟩,hd⟩ := common_generator hs h hn
  have hk : ∀ n ∈ R, 0 < n → ∃ k, n = k*g := by
    intro n hr hp
    obtain ⟨k,rfl⟩ := hd n hr hp
    exact ⟨k,Nat.mul_comm _ _⟩
  obtain ⟨v,hv⟩ := slope_exists hb h (by
    obtain ⟨r,hr,hp⟩ := hn
    obtain ⟨k,rfl⟩ := hk r hr hp
    exact ⟨k,hr,hp⟩)
  refine ⟨↑(v/g/q : ℝ), ?_⟩
  intro n hr hp
  obtain ⟨k,rfl⟩ := hk n hr hp
  obtain ⟨lo,hi⟩ := hv k hr hp
  obtain ⟨d,hd'⟩ := offset_dvd hb k
  have hc : (offset b g c k : ℝ) = (q : ℝ)*d := by exact_mod_cast hd'
  have hv' : ((k*g : ℕ) : ℝ) * (v/g/q) - (d : ℝ) =
      ((k : ℝ)*v - offset b g c k) / q := by
    rw [Nat.cast_mul, hc]
    field_simp
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← torus_sub_integer _ d, hv']
  apply torus_norm_lower
  · exact div_le_div_of_nonneg_right lo (by positivity)
  rw [div_le_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  linarith

/-- Proposition 1.1, with *all* signed shifts, including zero. -/
theorem three_colors (c : ℤ → Fin 3) :
    ∃ α : Torus, ∀ s : ℤ, ‖s • α‖ < (1 : ℝ) / 3 →
      ∃ x : ℤ, c (x+s) = c x := by
  let R := {n : ℕ | ∀ x : ℤ, c (x+n) ≠ c x}
  have h : Proper R c := fun _ hn _ => hn
  obtain ⟨α,ha⟩ := proper_character (by decide) le_rfl h
  refine ⟨α, ?_⟩
  have hpos (n : ℕ) (hn : ‖n • α‖ < 1/3) : ∃ x : ℤ, c (x+n) = c x := by
    rcases Nat.eq_zero_or_pos n with h0|h0
    · exact ⟨0,by simp [h0]⟩
    by_contra! hne
    have ht := ha n hne h0
    norm_num at ht
    exact hn.not_ge ht
  intro s hs
  by_cases hp : 0 ≤ s
  · lift s to ℕ using hp
    rw [natCast_zsmul] at hs
    exact hpos _ hs
  have he : ((-s).toNat : ℤ) = -s := by omega
  obtain ⟨x,hx⟩ := hpos (-s).toNat (by
    rw [← natCast_zsmul, he, neg_smul, norm_neg]
    exact hs)
  refine ⟨x-s, ?_⟩
  rw [sub_add_cancel]
  rw [he, ← sub_eq_add_neg] at hx
  exact hx.symm

theorem tests_not_colorable {R : Set ℕ} {q d : ℕ} {ε : ℝ}
    (ht : Tests R d ε) (hd : 0 < d) (hq : 0 < q) (hs : q ≤ 3)
    (he : ε ≤ 1/(q:ℝ)) : ¬ Colorable R q := by
  rintro ⟨c,h⟩
  obtain ⟨α,ha⟩ := proper_character hq hs h
  obtain ⟨n,hn,hp,hh⟩ := ht (fun _ => α)
  exact (hh ⟨0,hd⟩).not_ge (he.trans (ha n hn hp))

end Katznelson
end
