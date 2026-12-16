module

public import NilBohr.MalcevCompact
public import NilBohr.MalcevParameters
public import NilBohr.HirschSurjection
public import NilBohr.ComponentsAdapted
public import NilBohr.Leibman

/-! # Arithmetic recurrence by induction on successive cyclic quotients

The induction takes a polynomial map F and two evaluations a, b.
The evaluation at b is identically the group identity. After correcting
the first coordinate by an integer z we replace F(x) with

  σ(f(F(x) σ(z)))⁻¹ F(x) σ(z).

This is a polynomial map into the kernel, in the independent arguments
x and z. At x = b it is the identity for every z. This allows the next
induction step even though the integer correction z itself is rounded.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Malcev

open Arithmetic NilSystems.Components Function Filter Set Multiplicative
open scoped Topology Pointwise

variable {A G : Type} [AddCommMonoid A] [Group G]

theorem adjust (a b : ℕ → A) (ht : Test a b) (F : A → G)
    (hf : Poly F) (hb : ∀ n, F (b n) = 1) (f : G →* Multiplicative ℝ) :
    ∃ z : ℕ → ℤ, Germ (fun n => (z n : ℝ)) ∧
      Tendsto (fun n => (f (F (a n))).toAdd + (z n : ℝ)) arithmeticFilter (𝓝 0) := by
  have h := (ht _ (hf.map f)).sub
  simp only [hb,map_one,toAdd_one,sub_zero] at h
  obtain ⟨v,hv,hw⟩ := h
  choose z hz using hv.integral
  rw [show v = fun n => (z n : ℝ) from funext fun n => (hz n).symm] at hw hv
  exact ⟨z,hv.germ,hw⟩

variable {f : G →* Multiplicative ℝ} {σ : Multiplicative ℝ →* G}

def advance (hs : ∀ t, f (σ t) = t) (F : A → G) (u : A × ℤ) : f.ker :=
  Split.project hs (F u.1 * (σ (ofAdd 1))^u.2)

theorem proj_poly [Group.IsNilpotent G] (hs : ∀ t, f (σ t) = t) {F : A → G}
    (hf : Poly F) : Poly (fun x => Split.project hs (F x)) :=
  Poly.restrict (((hf.map f).map σ).inv.mul hf)

theorem advance_poly [Group.IsNilpotent G] (hs : ∀ t, f (σ t) = t)
    {F : A → G} (hf : Poly F) : Poly (advance hs F) :=
  proj_poly hs ((hf.comp (AddMonoidHom.fst A ℤ)).mul
    ((Poly.smulZ (σ (ofAdd 1))).comp (AddMonoidHom.snd A ℤ)))

omit [AddCommMonoid A] in
theorem advance_one (hs : ∀ t, f (σ t) = t) (F : A → G) (x : A) (hx : F x = 1) (n : ℤ) :
    advance hs F (x,n) = 1 := by
  apply Subtype.ext
  change (σ (f (F x * σ (ofAdd 1) ^ n)))⁻¹ * (F x * σ (ofAdd 1) ^ n) = 1
  rw [hx,one_mul,← map_zpow,hs,inv_mul_cancel]

omit [AddCommMonoid A] in
theorem decompose (hs : ∀ t, f (σ t) = t) (F : A → G) (x : A) (n : ℤ) :
    σ (ofAdd ((f (F x)).toAdd + (n : ℝ))) * (advance hs F (x,n) : G) =
      F x * σ (ofAdd 1) ^ n := by
  have he : f (F x * σ (ofAdd 1) ^ n) = ofAdd ((f (F x)).toAdd + (n : ℝ)) := by
    rw [map_mul,map_zpow,hs]
    apply Multiplicative.toAdd.injective
    simp
  rw [← he]
  exact mul_inv_cancel_left _ _

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [Group.IsNilpotent G] [ConnectedSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)]

omit [Group.IsNilpotent G] [ConnectedSpace G] [T2Space G] [DiscreteTopology Γ] in
theorem compact_finite [Finite Γ] : CompactSpace G := by
  obtain ⟨K,hk,_,hcov⟩ := covering_set Γ
  rw [← isCompact_univ_iff]
  have hh : K * (Γ : Set G) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨v,hv,a,ha,rfl⟩ := hcov x
    exact ⟨v,interior_subset hv,a,ha,rfl⟩
  rw [← hh]
  exact hk.mul (Set.toFinite _).isCompact

def Lifted (Γ : Subgroup G) : Prop :=
  ∀ (B : Type) [AddCommMonoid B] (a b : ℕ → B), Test a b →
    ∀ (F : B → G), Poly F → (∀ n, F (b n) = 1) →
      ∃ γ : ℕ → G, (∀ n, γ n ∈ Γ) ∧
        Tendsto (fun n => F (a n) * γ n) arithmeticFilter (𝓝 1)

omit [T2Space G] [ConnectedSpace G] [LocallyCompactSpace G] [DiscreteTopology Γ]
    [CompactSpace (G ⧸ Γ)] in
theorem lift_kernel (hs : ∀ t, f (σ t) = t) (hc : Continuous σ) (hl : σ (ofAdd 1) ∈ Γ)
    (ih : Lifted (Γ.subgroupOf f.ker)) : Lifted Γ := by
  intro B _ a b ht F hF hb
  obtain ⟨z,hz,he⟩ := adjust a b ht F hF hb f
  obtain ⟨γ,hγ,hu⟩ := ih _ _ _ (ht.adjoin z hz) (advance hs F) (advance_poly hs hF)
    (fun n => advance_one hs F (b n) (hb n) (z n))
  refine ⟨fun n => σ (ofAdd 1) ^ z n * (γ n).val,
    fun n => Γ.mul_mem (Γ.zpow_mem hl _) (hγ n),?_⟩
  have hv : Tendsto (fun n => σ (ofAdd ((f (F (a n))).toAdd + (z n : ℝ))))
      arithmeticFilter (𝓝 (1 : G)) := by
    have hm : Tendsto (fun n => ofAdd ((f (F (a n))).toAdd + (z n : ℝ)))
        arithmeticFilter (𝓝 (1 : Multiplicative ℝ)) := he
    exact (hc.tendsto' _ _ (map_one σ)).comp hm
  have hw := (continuous_subtype_val.tendsto (1 : f.ker)).comp hu
  have hprod := hv.mul hw
  rw [Subgroup.coe_one,mul_one] at hprod
  apply hprod.congr
  intro n
  change σ (ofAdd _) * ((advance hs F (a n,z n) * γ n : f.ker) : G) = _
  rw [Subgroup.coe_mul,← mul_assoc,decompose hs,mul_assoc]

theorem lift_induction (R : LocalRoots G) (hi : Injective (fun x : G => x*x))
    (n : ℕ) (hn : Hirsch.Bound Γ n) : Lifted Γ := by
  induction n generalizing G with
  | zero =>
    have : Finite Γ := hn
    let : CompactSpace G := compact_finite Γ
    have : Subsingleton G := compact_trivial R hi
    intro B _ a b ht F hF hb
    exact ⟨fun _ => 1,fun _ => Γ.one_mem,
      tendsto_const_nhds.congr (fun _ => Subsingleton.elim _ _)⟩
  | succ n ih =>
    rcases finite_or_infinite Γ with hfin|hinf
    · let : CompactSpace G := compact_finite Γ
      have : Subsingleton G := compact_trivial R hi
      intro B _ a b ht F hF hb
      exact ⟨fun _ => 1,fun _ => Γ.one_mem,
        tendsto_const_nhds.congr (fun _ => Subsingleton.elim _ _)⟩
    let : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr (lattice_fg Γ)
    obtain ⟨p,hp⟩ := Hirsch.surjection Γ
    obtain ⟨q,hq,he⟩ := extend_lattice Γ p
    obtain ⟨s,hc,hs,_,_,_,⟨S⟩,⟨e⟩,hl⟩ := adapted Γ p hp q hq he R
    let : DiscreteTopology (Γ.subgroupOf q.ker) := discrete_restriction _ _
    have hi' : Injective (fun x : q.ker => x*x) := fun x y h =>
      Subtype.ext (hi (congrArg Subtype.val h))
    exact lift_kernel Γ hs hc hl (ih _ S hi' ((hn p hp).congr e))

theorem lifted (R : LocalRoots G) (hi : Injective (fun x : G => x*x)) : Lifted Γ := by
  let : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr (lattice_fg Γ)
  obtain ⟨n,hn⟩ := Hirsch.bounded Γ
  exact lift_induction Γ R hi n hn

end NilBohr.Malcev
