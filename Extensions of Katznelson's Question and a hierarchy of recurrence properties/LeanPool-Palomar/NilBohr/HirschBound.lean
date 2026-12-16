module

public import NilBohr.MalcevPowers
public import NilBohr.ComponentsLattice

/-!
# A bound on repeated kernels of maps to the infinite cyclic group

A finite central series with cyclic factors gives a numerical bound.
For a subgroup, count those factors in which it has nontrivial image
after intersection with the upper end of the factor. Passing to the
kernel of a nonzero map to the integers loses at least one such factor.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Hirsch

open Function Subgroup
open scoped Classical

/-- After at most `n` successive kernels of epimorphisms to the infinite
cyclic group, one reaches a finite group or cannot continue. -/
def Bound (G : Type) [Group G] : ℕ → Prop
  | 0 => Finite G
  | n+1 => ∀ p : G →* Multiplicative ℤ, Surjective p → Bound p.ker n

theorem Bound.congr {G H : Type} [Group G] [Group H] {n : ℕ}
    (h : Bound G n) (e : G ≃* H) : Bound H n := by
  induction n generalizing G H with
  | zero => exact e.toEquiv.finite_iff.mp h
  | succ n ih =>
    intro p hp
    have hf := h (p.comp (e : G →* H)) (hp.comp e.surjective)
    rw [MonoidHom.ker_comp_mulEquiv] at hf
    exact ih hf (p.ker.equivMapOfInjective e.symm.toMonoidHom e.symm.injective).symm

variable {G H : Type} [Group G] [Group H]

abbrev Layers (G : Type) [Group G] := List (Subgroup G × Subgroup G)

/-- A chain made by adjoining one generator modulo a normal subgroup. -/
inductive Chain : Subgroup G → Layers G → Prop
  | bot : Chain ⊥ []
  | step {N : Subgroup G} {l : Layers G} (h : Chain N l) (hn : N.Normal) (x : G) :
      Chain (zpowers x ⊔ N) ((N, zpowers x ⊔ N) :: l)

def count (B : Subgroup G) : Layers G → ℕ
  | [] => 0
  | (N, K) :: l => count B l + if B ⊓ K ≤ N then 0 else 1

theorem count_le {A B : Subgroup G} (h : A ≤ B) (l : Layers G) : count A l ≤ count B l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    obtain ⟨N,K⟩ := x
    simp only [count]
    have hh : B ⊓ K ≤ N → A ⊓ K ≤ N := fun e => (inf_le_inf_right _ h).trans e
    split_ifs <;> first | omega | solve_by_elim

theorem count_pos {A : Subgroup G} {l : Layers G} (h : Chain A l)
    (B : Subgroup G) (y : G) (hy : y ∈ A) (hyB : y ∈ B) (hny : y ≠ 1) : 0 < count B l := by
  induction h with
  | bot => exact False.elim (hny (mem_bot.mp hy))
  | @step N l h hn x ih =>
    rw [count]
    split
    · rename_i he
      exact ih (he ⟨hyB,hy⟩)
    · omega

/-- If a map vanishes below the current layer but is nonzero on this
layer, its kernel misses the whole layer outside its lower end. -/
theorem kernel_falls {N : Subgroup G} [N.Normal] (x : G) (f : H →* G)
    (p : H →* Multiplicative ℤ) (hzero : ∀ y, f y ∈ N → p y = 1)
    {y : H} (hy : f y ∈ zpowers x ⊔ N) (hpy : p y ≠ 1) :
    p.ker.map f ⊓ (zpowers x ⊔ N) ≤ N := by
  intro z hz
  obtain ⟨⟨w,hw,rfl⟩,hfw⟩ := hz
  obtain ⟨a,⟨r,rfl⟩,b,hb,he⟩ := mem_sup_of_normal_right.mp hy
  obtain ⟨c,⟨s,rfl⟩,d,hd,hf⟩ := mem_sup_of_normal_right.mp hfw
  by_cases hs : s = 0
  · simpa only [← hf, hs, zpow_zero, one_mul] using hd
  let q := QuotientGroup.mk' N
  have qy : q (f y) = q x ^ r := by rw [← he,map_mul,map_zpow,show q b = 1 from
    (QuotientGroup.eq_one_iff _).mpr hb, mul_one]
  have qw : q (f w) = q x ^ s := by rw [← hf,map_mul,map_zpow,show q d = 1 from
    (QuotientGroup.eq_one_iff _).mpr hd, mul_one]
  have hN : f ((w ^ r)⁻¹ * y ^ s) ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (f ((w ^ r)⁻¹ * y ^ s)) = 1
    rw [map_mul,map_inv,map_zpow,map_zpow,map_mul,map_inv,map_zpow,map_zpow,
      qy,qw,← zpow_mul,← zpow_mul,mul_comm r s,inv_mul_cancel]
  have hz := hzero _ hN
  rw [map_mul,map_inv,map_zpow,map_zpow,MonoidHom.mem_ker.mp hw,one_zpow,inv_one,one_mul] at hz
  exact False.elim (hpy ((IsMulTorsionFree.zpow_eq_one_iff_left hs).mp hz))

theorem count_strict {A : Subgroup G} {l : Layers G} (h : Chain A l) (f : H →* G) (hf : Injective f)
    (p : H →* Multiplicative ℤ) (hex : ∃ y, f y ∈ A ∧ p y ≠ 1) :
    count (p.ker.map f) l < count f.range l := by
  induction h with
  | bot =>
    obtain ⟨y,hy,hpy⟩ := hex
    -- Injectivity is used at the bottom of the series.
    exact False.elim (hpy (by rw [show y = 1 from hf (by rw [map_one]; exact mem_bot.mp hy),
      map_one]))
  | @step N l h hn x ih =>
    have hle : p.ker.map f ≤ f.range := fun _ ⟨w,_,hw⟩ => ⟨w,hw⟩
    rw [count,count]
    by_cases hh : ∃ y, f y ∈ N ∧ p y ≠ 1
    · have hlt := ih hh
      have hmono : f.range ⊓ (zpowers x ⊔ N) ≤ N → p.ker.map f ⊓ (zpowers x ⊔ N) ≤ N :=
        fun he => (inf_le_inf_right _ hle).trans he
      split_ifs <;> first | omega | solve_by_elim
    · push Not at hh
      obtain ⟨y,hy,hpy⟩ := hex
      have hk := kernel_falls x f p hh hy hpy
      have hnk : ¬f.range ⊓ (zpowers x ⊔ N) ≤ N :=
        fun he => hpy (hh y (he ⟨⟨y,rfl⟩,hy⟩))
      rw [ite_eq_left hk, ite_eq_right hnk]
      exact Nat.lt_succ_of_le (count_le hle l)

theorem bound_of_chain {l : Layers G} (h : Chain (⊤ : Subgroup G) l)
    (f : H →* G) (hf : Injective f) {n : ℕ} (hc : count f.range l ≤ n) :
    Bound H n := by
  induction n generalizing H with
  | zero =>
    have hone (y : H) : y = 1 := by
      apply hf
      rw [map_one]
      by_contra hh
      exact (Nat.not_lt_of_le hc) (count_pos h _ (f y) (mem_top _) ⟨y,rfl⟩ hh)
    have : Subsingleton H := ⟨fun y z => (hone y).trans (hone z).symm⟩
    exact inferInstanceAs (Finite H)
  | succ n ih =>
    intro p hp
    obtain ⟨y,hy⟩ := hp (Multiplicative.ofAdd (1 : ℤ))
    have hpy : p y ≠ 1 := by rw [hy]; decide
    have hlt := count_strict h f hf p ⟨y,mem_top _,hpy⟩
    apply ih (f.comp p.ker.subtype) (hf.comp p.ker.subtype_injective)
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    omega

end NilBohr.Hirsch
