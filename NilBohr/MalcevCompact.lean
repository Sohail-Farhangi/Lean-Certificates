module

public import NilBohr.MalcevLoops
public import NilBohr.ComponentsFlow

/-! # Compactness and local contraction in a nilpotent group

Local contraction of the square root rules out small subgroups.
Compactness gives uniform smallness of commutators with any sufficiently
small element. Thus central commutators vanish. Once the group is
abelian, unique square roots and compactness imply triviality.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Malcev

open NilSystems.Components Function Subgroup Topology Filter
open Set hiding center centralizer mem_center_iff mem_centralizer_iff
open scoped commutatorElement Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G]

omit [IsTopologicalGroup G] in
theorem no_small (R : LocalRoots G) (x : G) (hx : ∀ n : ℕ, x^n ∈ R.U) : x = 1 := by
  have he (m n : ℕ) : R.s^[n] ((x^m)^(2^n)) = x^m := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_mul,pow_two,iterate_succ_apply]
      have hu : (x^m)^(2^n) ∈ R.U := by rw [← pow_mul]; exact hx _
      have hv : (x^m)^(2^n) * (x^m)^(2^n) ∈ R.U := by
        rw [← pow_two,← pow_mul,← pow_mul]
        exact hx _
      rw [show R.s ((x^m)^(2^n) * (x^m)^(2^n)) = (x^m)^(2^n) from
        R.inj (R.maps hv) hu (R.sq _ hv),ih]
  by_contra hn
  obtain ⟨n,h⟩ := (R.shrink {x}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds
    (show (1 : G) ≠ x from Ne.symm hn))).exists
  have he' := he 1 n
  rw [pow_one] at he'
  exact h (hx (2^n)) he'

omit [T2Space G] in
theorem full [PreconnectedSpace G] (P : Subgroup G) (h : (P : Set G) ∈ 𝓝 (1 : G)) :
    P = ⊤ := by
  have ho := P.isOpen_of_mem_nhds h
  have hc : IsClopen (P : Set G) := ⟨P.isClosed_of_isOpen ho,ho⟩
  exact SetLike.coe_injective (hc.eq_univ ⟨1,P.one_mem⟩)

variable [CompactSpace G] [ConnectedSpace G]

omit [T2Space G] [ConnectedSpace G] in
theorem uniform_comm (R : LocalRoots G) :
    ∀ᶠ y in 𝓝 (1 : G), ∀ x : G, ⁅x,y⁆ ∈ R.U := by
  have hc : Continuous (fun z : G × G => ⁅z.1,z.2⁆) := by
    simp only [commutatorElement_def]
    fun_prop
  obtain ⟨A,B,_,hb,ha,h1,hab⟩ :=
    generalized_tube_lemma isCompact_univ (isCompact_singleton (x := (1 : G)))
      (R.ho.preimage hc) (by
        rintro ⟨x,y⟩ ⟨_,(rfl : y = 1)⟩
        change ⁅x,(1 : G)⁆ ∈ R.U
        rw [commutatorElement_one_right]
        exact R.h1)
  filter_upwards [hb.mem_nhds (h1 rfl)] with y hy x
  exact hab (show (x,y) ∈ A ×ˢ B from ⟨ha (mem_univ x),hy⟩)

theorem compact_central (R : LocalRoots G) (z : G)
    (hz : ∀ y : G, ⁅z,y⁆ ∈ center G) : z ∈ center G := by
  let P := centralizer ({z} : Set G)
  have he : P = ⊤ := by
    apply full
    filter_upwards [uniform_comm R] with y hy
    have hc : Commute z ⁅z,y⁆ := mem_center_iff.mp (hz y) z
    have h : ⁅z,y⁆ = 1 := no_small R _ fun n => by
      rw [hc.commutatorElement_pow_left]
      exact hy _
    exact mem_centralizer_iff.mpr fun w hw => by
      rw [show w = z from hw]
      exact commutatorElement_eq_one_iff_mul_comm.mp h
  apply mem_center_iff.mpr
  intro y
  have hy : y ∈ P := he.symm ▸ mem_top _
  exact (mem_centralizer_iff.mp hy z rfl).symm

theorem compact_comm [Group.IsNilpotent G] (R : LocalRoots G) (x y : G) : Commute x y := by
  have hl (i : ℕ) : upperCentralSeries G i ≤ center G := by
    induction i with
    | zero => exact bot_le
    | succ i ih =>
      exact fun z hz => compact_central R z fun a => ih (mem_upperCentralSeries_succ_iff.mp hz a)
  have h := hl (Group.nilpotencyClass G)
  rw [upperCentralSeries_nilpotencyClass] at h
  exact mem_center_iff.mp (h (mem_top y)) x

theorem compact_trivial [Group.IsNilpotent G] (R : LocalRoots G)
    (hi : Injective (fun x : G => x*x)) : Subsingleton G := by
  let q : G →* G :=
    { toFun := fun x => x*x
      map_one' := one_mul _
      map_mul' := fun x y => by
        simp only [← pow_two]
        exact (compact_comm R x y).mul_pow _ }
  have hs : Surjective q := by
    have e : q = (fun x : G => x ^ 2) := by funext x; exact (pow_two _).symm
    rw [e]
    apply power_surjective_local
    exact mem_of_superset (R.ho.mem_nhds R.h1)
      (fun x hx => ⟨R.s x,by simpa only [pow_two] using R.sq x hx⟩)
  let r := (MulEquiv.ofBijective q ⟨hi,hs⟩).symm
  have hu (x : G) (hx : x ∈ R.U) (n : ℕ) : r^[n] x = R.s^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply' R.s,ih]
      apply hi
      exact (r.symm_apply_apply _).trans (R.sq _ (R.maps.iterate n hx)).symm
  have ht (x : G) (hx : x ∈ R.U) : Tendsto (fun n : ℕ => r^[n] x) atTop (𝓝 1) := by
    intro W hw
    exact (R.shrink W hw).mono fun n hn => by
      change r^[n] x ∈ W
      rw [hu _ hx]
      exact hn hx
  let P : Subgroup G :=
    { carrier := {x | Tendsto (fun n : ℕ => r^[n] x) atTop (𝓝 1)}
      one_mem' := ht _ R.h1
      mul_mem' := by
        intro a b ha hb
        have he (n : ℕ) : r^[n] (a*b) = r^[n] a * r^[n] b := by
          induction n with
          | zero => rfl
          | succ n ih => simp only [iterate_succ_apply',ih,map_mul]
        simpa only [he,one_mul,mem_ofPred_eq] using
          (show Tendsto (fun n : ℕ => r^[n] a) atTop (𝓝 1) from ha).mul
            (show Tendsto (fun n : ℕ => r^[n] b) atTop (𝓝 1) from hb)
      inv_mem' := by
        intro a ha
        have he (n : ℕ) : r^[n] a⁻¹ = (r^[n] a)⁻¹ := by
          induction n with
          | zero => rfl
          | succ n ih => simp only [iterate_succ_apply',ih,map_inv]
        simpa only [he,inv_one,mem_ofPred_eq] using
          (show Tendsto (fun n : ℕ => r^[n] a) atTop (𝓝 1) from ha).inv }
  have htop : P = ⊤ := full P (mem_of_superset (R.ho.mem_nhds R.h1) (fun x hx => ht x hx))
  have hall (x : G) : Tendsto (fun n : ℕ => r^[n] x) atTop (𝓝 1) :=
    (show x ∈ P by rw [htop]; exact mem_top x)
  have hc : Continuous q := continuous_id.mul continuous_id
  have hr : Continuous r :=
    (Continuous.homeoOfEquivCompactToT2 (show Continuous (MulEquiv.ofBijective q ⟨hi,hs⟩).toEquiv from hc)).symm.continuous
  let V (n : ℕ) := r^[n] ⁻¹' R.U
  have hcov : (univ : Set G) ⊆ ⋃ n : ℕ, V n := fun x _ =>
    mem_iUnion.mpr ((hall x).eventually (R.ho.eventually_mem R.h1)).exists
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover V
    (fun n => R.ho.preimage (hr.iterate n)) hcov
  have hu' (x : G) : x ∈ R.U := by
    obtain ⟨y,rfl⟩ := (r.surjective.iterate (F.sup id)) x
    obtain ⟨n,hn,hy⟩ := mem_iUnion₂.mp (hF (mem_univ y))
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show n ≤ F.sup id from Finset.le_sup (f := id) hn)
    rw [hm,add_comm,iterate_add_apply,hu _ hy]
    exact R.maps.iterate m hy
  exact ⟨fun x y => (no_small R x (fun _ => hu' _)).trans (no_small R y (fun _ => hu' _)).symm⟩

end NilBohr.Malcev
