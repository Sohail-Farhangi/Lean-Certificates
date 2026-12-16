module
public import Katznelson.Trace
public import Katznelson.Survey

/-! A succession of disjoint drift intervals yields fresh observations. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

def milestone (U : ℕ) (i : Fin J) : ℤ := ↑(i.val * (2*U+1))

theorem apart {p : ℕ} (hp : J*(2*U+1) + 2*U < p)
    {t u : Fin J} {a b : ℤ} (ha : |a| ≤ U) (hb : |b| ≤ U)
    (he : ((milestone U t - a : ℤ) : ZMod p) = ((milestone U u - b : ℤ) : ZMod p)) :
    t = u := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  rw [abs_le] at ha hb
  have ht := Nat.mul_le_mul_right (2*U+1) t.isLt.le
  have hu := Nat.mul_le_mul_right (2*U+1) u.isLt.le
  unfold milestone at he
  have hf := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by omega)
  apply Fin.ext
  rcases lt_trichotomy t.val u.val with h|h|h
  · have hm := Nat.mul_le_mul_right (2*U+1) (show t.val+1 ≤ u.val from h)
    rw [Nat.add_mul,one_mul] at hm
    omega
  · exact h
  have hm := Nat.mul_le_mul_right (2*U+1) (show u.val+1 ≤ t.val from h)
  rw [Nat.add_mul,one_mul] at hm
  omega

variable (H : Rows n M s)

def Bad (j : Fin n) (z : H.Seed P) (U R : ℕ) (x : H.V) :=
  ∃ i : Fin n, j.val ≤ i.val ∧ ∃ d : Displacements n U, ∀ q : Fin P,
    ‖H.vec z i x (decode d) q‖ ≤ R

def Jump (j : Fin n) (z : H.Seed P) (U R : ℕ) (x y : H.V) (e : ℤ) :=
  H.Bad j z U R x ∧ H.Bad j z U R y ∧
    ∃ a : H.Letter, y = x + H.motion a ∧ e = H.change j a

variable {j : Fin n} {z : H.Seed P}

theorem jump_bound (x y : H.V) (e : ℤ) (h : H.Jump j z U R x y e) : |e| ≤ 1 := by
  obtain ⟨_,_,a,_,rfl⟩ := h
  exact H.change_one _ a

theorem jump_rev (x y : H.V) (e : ℤ) (h : H.Jump j z U R x y e) :
    H.Jump j z U R y x (-e) := by
  obtain ⟨hx,hy,a,rfl,rfl⟩ := h
  refine ⟨hy,hx,?_⟩
  rcases a with ⟨b,i⟩|⟨l,u⟩
  · refine ⟨.inl (!b,i),?_⟩
    cases b <;> simp [motion,change]
  refine ⟨.inr ⟨l,-u⟩,?_⟩
  simp [motion,change,Pi.single_neg]


theorem limited (hc : H.Clean N J U R z) {ν : ℝ}
    (hm : J*(2*U+1)+2*U ≤ M^2) (hg : (J:ℝ)*(2*U+1) ≤ ν*N)
    (j : Fin n) : Limited (H.Jump j z U R) N ν := by
  intro f d h
  by_contra! hl
  have hd : ∀ t < N, |d t| ≤ 1 := fun t ht => H.jump_bound _ _ _ (h t ht)
  have hgt : (↑(J*(2*U+1)) : ℤ) < drift d N := by
    exact_mod_cast (hg.trans_lt hl)
  choose v hv using fun t : Fin J =>
    first_visit hd (milestone U t) (by unfold milestone; positivity)
      ((Int.ofNat_le.mpr (Nat.mul_le_mul_right _ t.isLt.le)).trans_lt hgt)
  choose a ha using fun t : Fin N => (h t t.isLt).2.2
  have haf : H.Follows j f d a := ha
  choose k hk using fun t : Fin J => (h (v t) (v t).isLt).1
  choose o ho using fun t : Fin J => (hk t).2
  let b : H.Listing N J U := (f 0,a,fun t => (v t,k t,o t))
  have hs (t : Fin J) : H.seen b t = f (v t) := H.located haf _ (v t).isLt.le
  apply hc b
  · rintro ⟨t,q⟩ ⟨u,q'⟩ l l' hfree he
    change (H.key (k t) (H.seen b t) (decode (o t)) l,q) =
      (H.key (k u) (H.seen b u) (decode (o u)) l',q') at he
    rw [hs,hs] at he
    obtain ⟨he₁,rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl,_,hr⟩ := H.read _ _ _ _ _ _ _ _ he₁
    have hu := hr j (hk t).1
    rw [H.reading haf hfree _ (v t).isLt.le,H.reading haf hfree _ (v u).isLt.le,
      hv,hv,add_sub_assoc,add_sub_assoc] at hu
    have ht := apart (hm.trans_lt (H.large l j)) (decode_bound (o t) j)
      (decode_bound (o u) j) (t := t) (u := u)
      (by simp only [Int.cast_sub]; exact add_left_cancel hu)
    exact ⟨Prod.ext ht rfl,rfl⟩
  intro t q
  rw [hs]
  exact ho t q

end Katznelson.FiniteRotation.Rows
end
