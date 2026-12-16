module

public import NilBohr.ComponentsPolynomial
public import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Power maps on nilpotent groups -/

@[expose] public section
noncomputable section

namespace NilBohr.Malcev
open Function Subgroup Set Topology
open scoped commutatorElement

variable {G : Type} [Group G]

abbrev L (G : Type) [Group G] (i : ℕ) := (⊤ : Subgroup G).lowerCentralSeries i

def proj (G : Type) [Group G] (i : ℕ) := QuotientGroup.mk' (L G i)

theorem comm {x : G} {i : ℕ} (hx : x ∈ L G i) (y : G) :
    Commute (proj G (i+1) x) (proj G (i+1) y) := by
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (commutator_mem_commutator hx (mem_top _))

/-- Elements that are m-th powers in a particular lower central factor. -/
def powers (G : Type) [Group G] (m i : ℕ) : Subgroup G where
  carrier := { x | ∃ y ∈ L G i, proj G (i+1) y ^ m = proj G (i+1) x }
  one_mem' := ⟨1,one_mem _,by rw [map_one,one_pow]⟩
  inv_mem' := by
    rintro x ⟨a,ha,he⟩
    exact ⟨a⁻¹,inv_mem ha,by rw [map_inv,map_inv,inv_pow,he]⟩
  mul_mem' := by
    rintro x y ⟨a,ha,he⟩ ⟨b,hb,hf⟩
    exact ⟨a*b,mul_mem ha hb,by rw [map_mul,map_mul,(comm ha b).mul_pow,he,hf]⟩

theorem powers_succ {m i : ℕ} (h : L G i ≤ powers G m i) :
    L G (i+1) ≤ powers G m (i+1) := by
  apply commutator_le.mpr
  intro x hx y _
  obtain ⟨a,ha,he⟩ := h hx
  have hd : (a^m)⁻¹ * x ∈ L G (i+1) := QuotientGroup.eq.mp
    (show proj G (i+1) (a^m) = proj G (i+1) x by rw [map_pow,he])
  have hmem : ⁅a,y⁆ ∈ L G (i+1) := commutator_mem_commutator ha (mem_top _)
  refine ⟨⁅a,y⁆,hmem,?_⟩
  let p := proj G (i+2)
  have hc : Commute (p a) ⁅p a,p y⁆ := by
    rw [← map_commutatorElement]
    exact (comm hmem a).symm
  have hz := (comm hd y).commutator_eq
  change (p ⁅a,y⁆)^m = p ⁅x,y⁆
  rw [map_commutatorElement,hc.commutatorElement_pow_left,← map_pow,
    ← map_commutatorElement,← mul_inv_cancel_left (a^m) x,
    commutatorElement_mul_left_eq_conj_mul,map_mul,map_mul,map_mul,map_commutatorElement]
  rw [map_commutatorElement,show ⁅p ((a ^ m)⁻¹ * x), p y⁆ = 1 from hz,mul_one,map_inv,mul_inv_cancel,one_mul]

theorem power_surjective [Group.IsNilpotent G] {m : ℕ} (h : L G 0 ≤ powers G m 0) :
    Surjective (fun x : G => x ^ m) := by
  have hstep (i : ℕ) : L G i ≤ powers G m i := by
    induction i with
    | zero => exact h
    | succ i ih => exact powers_succ ih
  intro x
  have happrox (i : ℕ) : ∃ a : G, (a ^ m)⁻¹ * x ∈ L G i := by
    induction i with
    | zero => exact ⟨1,mem_top _⟩
    | succ i ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb,he⟩ := hstep i ha
      refine ⟨a*b,QuotientGroup.eq.mp ?_⟩
      change proj G (i+1) ((a*b)^m) = proj G (i+1) x
      rw [map_pow,map_mul,(comm hb a).symm.mul_pow,he,map_mul,map_inv,map_pow,
        mul_inv_cancel_left]
  obtain ⟨i,hi⟩ := nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent G)
  obtain ⟨a,ha⟩ := happrox i
  change _ ∈ (⊤ : Subgroup G).lowerCentralSeries i at ha
  rw [hi,mem_bot,inv_mul_eq_one] at ha
  exact ⟨a,ha⟩

theorem power_surjective_local [TopologicalSpace G] [IsTopologicalGroup G]
    [PreconnectedSpace G] [Group.IsNilpotent G] {m : ℕ}
    (h : range (fun x : G => x ^ m) ∈ 𝓝 (1 : G)) :
    Surjective (fun x : G => x ^ m) := by
  let P := powers G m 0
  have ho : IsOpen (P : Set G) := by
    apply P.isOpen_of_mem_nhds (g := 1)
    apply Filter.mem_of_superset h
    rintro _ ⟨a,rfl⟩
    exact ⟨a,mem_top _,(map_pow _ _ _).symm⟩
  have hc : IsClopen (P : Set G) := ⟨P.isClosed_of_isOpen ho,ho⟩
  apply power_surjective
  intro x _
  change x ∈ (P : Set G)
  rw [hc.eq_univ ⟨1,P.one_mem⟩]
  exact mem_univ x

theorem square_inj [Group.IsNilpotent G] (h : ∀ x : G, x*x = 1 → x = 1) :
    Injective (fun x : G => x*x) := by
  intro a b he
  change a*a = b*b at he
  let x := a*b⁻¹
  have hc : b*x*b⁻¹ = x⁻¹ := by
    have e : a = a⁻¹ * (b*b) := by rw [← he,inv_mul_cancel_left]
    change b*(a*b⁻¹)*b⁻¹ = (a*b⁻¹)⁻¹
    conv_lhs => rw [e]
    group
  obtain ⟨c,hc'⟩ := nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent G)
  have aux (n : ℕ) (y : G) (hy : b*y*b⁻¹ = y⁻¹) (hm : y ∈ L G n) (hn : n ≤ c) :
      y = 1 := by
    induction hn using Nat.decreasingInduction generalizing y with
    | self =>
      change _ ∈ (⊤ : Subgroup G).lowerCentralSeries c at hm
      rwa [hc',mem_bot] at hm
    | of_succ n _ ih =>
      apply h
      apply ih
      · rw [mul_inv_rev,← hy]
        group
      · have hi : ⁅y,b⁆ = y*y := by
          have e := congrArg Inv.inv hy
          rw [mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,← mul_assoc] at e
          rw [commutatorElement_def,mul_assoc,mul_assoc,← mul_assoc b,e]
        rw [← hi]
        exact commutator_mem_commutator hm (mem_top _)
  exact mul_inv_eq_one.mp (aux 0 x hc (mem_top _) (Nat.zero_le _))

end NilBohr.Malcev
