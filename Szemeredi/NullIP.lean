module

public import Szemeredi.NullIPDensity
public import Szemeredi.NullIPRank

/-! # The null set of rank thirteen contains no coset of a nontrivial normal subgroup -/
@[expose] public section
noncomputable section
namespace Szemeredi.NullIP

variable {a b c d : Letter} {x y w : F} {N : Subgroup F}

theorem flip_flip (a : Letter) : flip (flip a) = a := by simp [flip]
theorem flip_ne (a : Letter) : flip a ≠ a := by
  rcases a with ⟨i,_|_⟩ <;> simp [flip]

/-- Among four letters we can avoid any three. -/
theorem avoid (a b c : Letter) : ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d := by
  have h : ({a,b,c} : Finset Letter).card < (Finset.univ : Finset Letter).card := by
    have h₁ := Finset.card_insert_le a ({b,c} : Finset Letter)
    have h₂ := Finset.card_insert_le b ({c} : Finset Letter)
    rw [Finset.card_singleton] at h₂
    rw [Finset.card_univ,show Fintype.card Letter = 4 by decide]
    omega
  obtain ⟨d,_,hd⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  exact ⟨d,fun e => hd (Or.inl e.symm),fun e => hd (Or.inr (Or.inl e.symm)),
    fun e => hd (Or.inr (Or.inr e.symm))⟩

theorem connector (c u v : Letter) : ∃ d, Link c d ∧ Link d u ∧ Link v (flip d) := by
  obtain ⟨d,hc,hu,hv⟩ := avoid (flip c) (flip u) v
  exact ⟨d,by simpa [flip_flip] using (link_flip.mpr hc.symm).symm,
    by simpa [flip_flip] using link_flip.mpr hu.symm,link_flip.mpr hv⟩

/-- Conjugation by a reduced two-letter word suffices to prescribe the first
and last letters, even when the original element is not cyclically reduced. -/
theorem prepare [N.Normal] (hN : N ≠ ⊥) (c : Letter) :
    ∃ x ∈ N, Ends x c (flip c) := by
  obtain ⟨z,hz⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN
  obtain ⟨u,v,he⟩ := ends_of_ne (x := z.val) fun h => hz (Subtype.ext h)
  obtain ⟨d,j₁,j₂,j₃⟩ := connector c u v
  have hp := (ends_letter c).mul (ends_letter d) j₁
  exact ⟨_,Subgroup.Normal.conj_mem _ z.property (letter c * letter d),
    (hp.mul he j₂).mul hp.inv j₃⟩

def wrap (a : Letter) (x : F) : F := letter a * x * (letter a)⁻¹

theorem wrap_mem [N.Normal] (hx : x ∈ N) (a : Letter) : wrap a x ∈ N :=
  Subgroup.Normal.conj_mem _ hx (letter a)

theorem wrap_ends (hx : Ends x c (flip c)) (h : a.1 ≠ c.1) :
    Ends (wrap a x) a (flip a) :=
  ((ends_letter a).mul hx (link_diff h)).mul (ends_letter a).inv (link_diff h.symm)

theorem extend_ends (hx : Ends x a (flip a)) :
    Ends (wrap a x) a (flip a) :=
  ((ends_letter a).mul hx (link_self _)).mul (ends_letter a).inv (link_self _)

theorem extend_parity (hx : Ends x a (flip a)) :
    q (a,a) (wrap a x) = 1 + q (a,a) x := by
  unfold wrap
  rw [((ends_letter a).mul hx (link_self _)).q_mul (ends_letter a).inv (link_self _),
    (ends_letter a).q_mul hx (link_self _),← letter_flip]
  simp [edge,flip_ne,-letter_flip]

theorem incompatible_wrapping (hx : Ends x a (flip a)) (hy : Ends y b a)
    (j : Link (flip a) b) : x*y ∈ B → wrap a x * y ∉ B := by
  intro h h'
  have hp := h a a (hx.mul hy j) (link_self _)
  have hp' := h' a a ((extend_ends hx).mul hy j) (link_self _)
  rw [hx.q_mul hy j,add_assoc] at hp
  rw [(extend_ends hx).q_mul hy j,extend_parity hx,add_assoc,add_assoc,hp] at hp'
  exact one_ne_zero (add_right_cancel (hp'.trans (zero_add _).symm))

theorem fresh (w : F) : ∃ a, ∀ u v, Ends w u v → u ≠ a ∧ v ≠ a := by
  by_cases hw : w = 1
  · refine ⟨(0,true),fun u v h => ?_⟩
    have := h.hd
    simp [hw] at this
  obtain ⟨u,v,he⟩ := ends_of_ne hw
  obtain ⟨a,hu,hv,_⟩ := avoid u v v
  refine ⟨a,fun b c h => ?_⟩
  obtain ⟨rfl,rfl⟩ := he.unique h
  exact ⟨hu,hv⟩

theorem suffix (ha : ∀ u v, Ends w u v → u ≠ a ∧ v ≠ a) (hy : Ends y (flip a) a) :
    ∃ b, Ends (w*y) b a ∧ Link (flip a) b := by
  by_cases hw : w = 1
  · rw [hw,one_mul]
    exact ⟨_,hy,link_self _⟩
  obtain ⟨u,v,he⟩ := ends_of_ne hw
  obtain ⟨hu,hv⟩ := ha u v he
  exact ⟨u,he.mul hy (link_flip.mpr hv),(link_flip.mpr hu).symm⟩

/-- Both conjugates lie in the normal subgroup. At least one resulting
word in the chosen coset fails the defining parity test. -/
theorem no_coset (w : F) (N : Subgroup F) [hn : N.Normal] (hN : N ≠ ⊥) :
    ∃ z ∈ N, w*z ∉ B := by
  obtain ⟨a,ha⟩ := fresh w
  obtain ⟨c,hc,_⟩ := partner a a
  obtain ⟨m,hm,he⟩ := prepare hN c
  have hx := wrap_ends he hc
  have hy := wrap_ends (a := flip a) he hc
  rw [flip_flip] at hy
  obtain ⟨b,hb,j⟩ := suffix ha hy
  by_contra! h
  have hr (z : F) (hz : z ∈ N) : z * (w * wrap (flip a) m) ∈ B := by
    have h' := h _ (N.mul_mem (hn.conj_mem' _ hz w) (wrap_mem hm (flip a)))
    simpa only [mul_assoc,mul_inv_cancel_left] using h'
  exact incompatible_wrapping hx hb j (hr _ (wrap_mem hm a))
    (hr _ (wrap_mem (wrap_mem hm a) a))

theorem not_pullback {H : Type*} [Group H] (π : F →* H) (hπ : ¬Function.Injective π)
    (D : Set H) : B ≠ π ⁻¹' D := by
  intro he
  have hm : (1 : F) ∈ B := (mem_iff 1).mpr (Or.inl rfl)
  obtain ⟨z,hz,hbad⟩ := no_coset 1 π.ker (mt π.ker_eq_bot_iff.mp hπ)
  rw [he,Set.mem_preimage] at hm hbad
  rw [map_mul,MonoidHom.mem_ker.mp hz,mul_one] at hbad
  exact hbad hm

attribute [local instance] wordCountable

theorem null_example :
    IPstar 13 B ∧
    (∀ l : List F, l.length = 13 →
      ∃ t : List F, t.Sublist l ∧ t ≠ [] ∧ t.length ≤ 2 ∧ t.prod ∈ B ∧ t.reverse.prod ∈ B) ∧
    dmp B = 0 ∧
    ∀ (w : F) (N : Subgroup F) [N.Normal], N ≠ ⊥ → ∃ z ∈ N, w*z ∉ B :=
  ⟨rank,both_orders,zero,fun w N _ => no_coset w N⟩

end Szemeredi.NullIP
