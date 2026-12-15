module

public import NilBohr.ComponentsRootDefs
public import Mathlib.Topology.Algebra.Group.Neighborhood
public import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Trapping neighborhoods for the local inverse of squaring

Uniform contraction on the entire initial neighborhood gives a compact
neighborhood K with s(K) contained in its interior. A smaller neighborhood
then keeps every root close enough to multiply s(K) back into K.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components.LocalRoots

open Filter Set Function
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] (R : LocalRoots G)

theorem one : R.s 1 = 1 :=
  R.inj (R.maps R.h1) R.h1 ((R.sq 1 R.h1).trans (mul_one _).symm)

theorem all_small {A : Set G} (ha : A ∈ 𝓝 (1 : G)) :
    ∀ᶠ x in 𝓝 (1 : G), ∀ n : ℕ, R.s^[n] x ∈ A := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (R.shrink _ ha)
  have he : ∀ᶠ x in 𝓝 (1 : G), ∀ n ∈ Finset.range N, R.s^[n] x ∈ A := by
    apply (eventually_all_finset _).mpr
    intro n _
    have hc := (R.cont.iterate R.maps n).continuousAt (R.ho.mem_nhds R.h1)
    have hf : IsFixedPt R.s 1 := R.one
    exact hc.tendsto (show A ∈ 𝓝 (R.s^[n] 1) by rwa [(hf.iterate n).eq])
  filter_upwards [he,R.ho.mem_nhds R.h1] with x hx hu
  intro n
  rcases lt_or_ge n N with hn|hn
  · exact hx n (Finset.mem_range.mpr hn)
  · exact hN n hn hu

variable [LocallyCompactSpace G] [T2Space G]

theorem trap_aux (B : Set G) (hb : B ∈ 𝓝 (1 : G)) (hc : IsCompact B)
    (U : Set G) (ho : IsOpen U) (hsu : U ⊆ R.U) (hu : B ⊆ U) (n : ℕ) :
    ∃ K ∈ 𝓝 (1 : G), IsCompact K ∧ K ⊆ U ∧
      ∀ x ∈ K, R.s^[n+1] x ∈ interior B → R.s x ∈ interior K := by
  induction n with
  | zero =>
    obtain ⟨L,hl,_,hi,hs⟩ := exists_compact_closed_between hc ho hu
    exact ⟨L,mem_of_superset hb (hi.trans interior_subset),hl,hs,fun x _ hx => by
      exact hi (show R.s x ∈ B from interior_subset hx)⟩
  | succ n ih =>
    obtain ⟨K,hk,hc',hu',ht⟩ := ih
    obtain ⟨L,hl,_,hi,hs⟩ := exists_compact_closed_between hc' ho hu'
    have hn : L ∈ 𝓝 (1 : G) := mem_of_superset hk (hi.trans interior_subset)
    have hpre : R.s ⁻¹' K ∈ 𝓝 (1 : G) :=
      (R.cont.continuousAt (R.ho.mem_nhds R.h1)).tendsto (by rwa [R.one])
    refine ⟨L ∩ R.s ⁻¹' K, inter_mem hn hpre,?_,inter_subset_left.trans hs,?_⟩
    · exact hl.of_isClosed_subset ((R.cont.mono (hs.trans hsu)).preimage_isClosed_of_isClosed
        hl.isClosed hc'.isClosed) inter_subset_left
    · intro x hx he
      rw [iterate_succ_apply] at he
      have hh := ht _ hx.2 he
      rw [mem_interior_iff_mem_nhds]
      exact inter_mem (mem_interior_iff_mem_nhds.mp (hi hx.2))
        ((R.cont.continuousAt (R.ho.mem_nhds (hsu (hu' hx.2)))).tendsto
          (mem_interior_iff_mem_nhds.mp hh))


theorem trap (V : Set G) (hv : V ∈ 𝓝 (1 : G)) :
    ∃ K ∈ 𝓝 (1 : G), IsCompact K ∧ K ⊆ R.U ∧ K ⊆ V ∧ MapsTo R.s K (interior K) := by
  have ho := R.ho.inter (isOpen_interior (s := V))
  obtain ⟨B,hb,hu,hc⟩ := local_compact_nhds
    (inter_mem (R.ho.mem_nhds R.h1) (interior_mem_nhds.mpr hv))
  obtain ⟨n,hn⟩ := eventually_atTop.mp (R.shrink _ (interior_mem_nhds.mpr hb))
  obtain ⟨K,hk,hc',hu',ht⟩ := R.trap_aux B hb hc _ ho inter_subset_left hu n
  exact ⟨K,hk,hc',hu'.trans inter_subset_left,hu'.trans (inter_subset_right.trans interior_subset),
    fun x hx => ht x hx (hn (n+1) (by omega) (hu' hx).1)⟩

omit [LocallyCompactSpace G] [T2Space G] in
theorem pow_roots {x : G} (hx : x ∈ R.U) (n m : ℕ) :
    (R.s^[n+m] x)^(2^n) = R.s^[m] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,pow_succ',pow_mul,pow_two,iterate_succ_apply',R.sq _ (R.maps.iterate _ hx),ih]

variable [IsTopologicalGroup G]

/-- Uniform smallness of all dyadic powers with exponent in [0,1). -/
theorem dyadic_small (V : Set G) (hv : V ∈ 𝓝 (1 : G)) :
    ∀ᶠ x in 𝓝 (1 : G), ∀ n : ℕ, ∀ k : ℕ, k < 2^n → (R.s^[n] x)^k ∈ V := by
  obtain ⟨K,hk,hc,hu,hv',hs⟩ := R.trap V hv
  obtain ⟨A,B,_,hb,ha,h1,hab⟩ :=
    generalized_tube_lemma (hc.image_of_continuousOn (R.cont.mono hu))
      (isCompact_singleton (x := (1 : G))) (isOpen_interior.preimage continuous_mul)
      (by
        rintro ⟨u,b⟩ ⟨⟨a,ha,rfl⟩,(rfl : b = 1)⟩
        exact show R.s a * 1 ∈ interior K by rw [mul_one]; exact hs ha)
  have hmul : ∀ a ∈ K, ∀ b ∈ B, R.s a * b ∈ K :=
    fun a h b h' => interior_subset (hab (show (R.s a, b) ∈ A ×ˢ B from ⟨ha ⟨a,h,rfl⟩,h'⟩))
  filter_upwards [R.ho.mem_nhds R.h1, R.all_small (hb.mem_nhds (h1 rfl))] with x hx hm
  suffices h : ∀ n t : ℕ, ∀ k : ℕ, k < 2^n → (R.s^[n+t] x)^k ∈ K from
    fun n k hl => hv' (h n 0 k hl)
  intro n
  induction n with
  | zero =>
    intro t k hl
    have : k = 0 := by simpa using hl
    rw [this,pow_zero]
    exact mem_of_mem_nhds hk
  | succ n ih =>
    intro t k hl
    rw [Nat.succ_add]
    by_cases h : k < 2^n
    · exact (by rw [← Nat.add_succ]; exact ih (t+1) k h)
    let j := k - 2^n
    have hj : j < 2^n := by rw [pow_succ] at hl; unfold j; omega
    have h1 := ih t j hj
    have h2 := ih (t+1) j hj
    rw [Nat.add_succ] at h2
    have he : (R.s^[n+t+1] x)^j = R.s ((R.s^[n+t] x)^j) := by
      apply R.inj (hu h2) (R.maps (hu h1))
      dsimp only
      rw [R.sq _ (hu h1),← pow_two,← pow_mul,Nat.mul_comm,pow_mul,pow_two,
        iterate_succ_apply',R.sq _ (R.maps.iterate _ hx)]
    rw [show k = j + 2^n by unfold j; omega,pow_add,he,← Nat.add_succ,R.pow_roots hx]
    exact hmul _ h1 _ (hm _)

end NilBohr.NilSystems.Components.LocalRoots
