module

public import NilBohr.ClopenCorrespondence
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# A compact abelian rotation joined to a minimal system

The return fiber is a closed subgroup. The quotient rotation is a
continuous image of the original system, with the image allowed to be a
proper subset of the quotient when the rotation vector is not minimal.
The proof does not assume that the original system is distal.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss
open ClopenCorrespondence Set Function Topology

variable {X A : Type} [TopologicalSpace X]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

def joint (T : X ≃ₜ X) (a : A) := T.prodCongr (Homeomorph.addRight a)

def translate (u : A) (p : X × A) := (p.1, p.2 + u)

theorem translate_cont (u : A) : Continuous (translate (X := X) u) :=
  continuous_fst.prodMk (continuous_snd.add continuous_const)

theorem joint_iterate (T : X ≃ₜ X) (a : A) (x : X) (u : A) (n : ℕ) :
    (joint T a)^[n] (x, u) = (T^[n] x, u + n • a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply', succ_nsmul, ← add_assoc]
    rfl

/-- Vertical translations preserving the entire minimal subset. -/
def stabilizer (M : Set (X × A)) : AddSubgroup A where
  carrier := {u | ∀ x y, (x,y) ∈ M ↔ (x,y+u) ∈ M}
  add_mem' := by
    intro u v hu hv x y
    rw [← add_assoc]
    exact (hu x y).trans (hv x (y + u))
  zero_mem' := fun x y => by simp
  neg_mem' := by
    intro u hu x y
    simpa only [neg_add_cancel_right] using (hu x (y + -u)).symm

variable [CompactSpace X] [T2Space X] [CompactSpace A]

/-- A minimal subset of the product projects onto the base. Its vertical
fibers are exactly the cosets of one closed subgroup. -/
theorem joint_fiber (T : X ≃ₜ X) (hT : ForwardMinimal T) (a : A) (x : X) :
    ∃ (H : AddSubgroup A) (π : X → A ⧸ H), IsClosed (H : Set A) ∧ Continuous π ∧
      (∀ y, π (T y) = π y + (a : A ⧸ H)) ∧
      ∀ b ∈ H, (x, b) ∈ closure (range fun n : ℕ => (T^[n+1] x, (n+1) • a)) := by
  let F := joint T a
  obtain ⟨M, _, hc, hne, hf, hmin⟩ := minimal_closed_subset F univ isClosed_univ
    ⟨(x,0), mem_univ _⟩ (mapsTo_univ _ _)
  have honto : ∀ y : X, ∃ u : A, (y,u) ∈ M := by
    intro y
    obtain ⟨⟨z,v⟩, hz⟩ := hne
    have hm : y ∈ Prod.fst '' M := by
      by_contra hy
      obtain ⟨n, _, hn⟩ := hT z _ (hc.isCompact.image continuous_fst).isClosed.isOpen_compl ⟨y,hy⟩
      refine hn ⟨F^[n] (z,v), hf.iterate n hz, ?_⟩
      rw [show F = joint T a from rfl, joint_iterate]
    obtain ⟨⟨_,u⟩, hu, rfl⟩ := hm
    exact ⟨u,hu⟩
  have htrans (u : A) (y : X) (v : A) (hv : (y,v) ∈ M) (hv' : (y,v+u) ∈ M) :
      ∀ z w, (z,w) ∈ M → (z,w+u) ∈ M := by
    have hEq : M ∩ (translate u ⁻¹' M) = M := by
      refine hmin _ (hc.inter (hc.preimage (translate_cont u))) ⟨(y,v),hv,hv'⟩ ?_ inter_subset_left
      rintro ⟨z,w⟩ ⟨hz, hw⟩
      refine ⟨hf hz, ?_⟩
      change (T z, w + a + u) ∈ M
      rw [add_right_comm]
      exact hf hw
    intro z w hzw
    exact (show (z,w) ∈ M ∩ (translate u ⁻¹' M) by rw [hEq]; exact hzw).2
  let H := stabilizer M
  have hdiff (y : X) (u v : A) (hu : (y,u) ∈ M) (hv : (y,v) ∈ M) : u - v ∈ H := by
    intro z w
    constructor
    · exact htrans (u - v) y v hv (by simpa using hu) z w
    · intro hw
      have hsub := htrans (v - u) y u hu (by simpa using hv) z (w + (u-v)) hw
      rwa [show w + (u - v) + (v - u) = w by abel] at hsub
  choose g hg using honto
  have hclosed : IsClosed (H : Set A) := by
    have heq : (H : Set A) = (fun b => (x, g x + b)) ⁻¹' M := by
      ext b
      constructor
      · intro hb
        exact (hb x (g x)).mp (hg x)
      · intro hb
        simpa using hdiff x (g x + b) (g x) hb (hg x)
    rw [heq]
    exact hc.preimage (continuous_const.prodMk (continuous_const.add continuous_id))
  let π (y : X) := (g y : A ⧸ H)
  have hπ (y : X) (u : A) (hu : (y,u) ∈ M) : π y = (u : A ⧸ H) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (hdiff _ _ _ (hg y) hu)
  have hcont : Continuous π := by
    let : CompactSpace M := isCompact_iff_compactSpace.mp hc.isCompact
    let p : M → X := fun z => z.val.1
    have hp : Continuous p := continuous_fst.comp continuous_subtype_val
    have hsurj : Surjective p := fun y => ⟨⟨(y,g y), hg y⟩,rfl⟩
    apply (hp.isClosedMap.isQuotientMap hp hsurj).continuous_iff.mpr
    have heq : π ∘ p = fun z : M => (z.val.2 : A ⧸ H) := funext fun z => hπ _ _ z.prop
    rw [heq]
    exact QuotientAddGroup.continuous_mk.comp (continuous_snd.comp continuous_subtype_val)
  refine ⟨H, π, hclosed, hcont, ?_, ?_⟩
  · intro y
    rw [hπ (T y) (g y + a) (hf (hg y)), QuotientAddGroup.mk_add]
  · intro b hb
    have hmem : (x,g x + b) ∈ M := (hb x _).mp (hg x)
    have hclosure : closure (range fun n : ℕ => F^[n+1] (x,g x)) = M := by
      refine hmin _ isClosed_closure (range_nonempty _).closure
        (positive_orbit_invariant _ _) (closure_minimal ?_ hc)
      rintro _ ⟨n,rfl⟩
      exact hf.iterate _ (hg x)
    have horb : (x,g x + b) ∈ closure (range fun n : ℕ => F^[n+1] (x,g x)) := by
      rwa [hclosure]
    have hmap : MapsTo (translate (-g x)) (range fun n : ℕ => F^[n+1] (x,g x))
        (range fun n : ℕ => (T^[n+1] x, (n+1) • a)) := by
      rintro _ ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      dsimp only
      rw [show F = joint T a from rfl, joint_iterate]
      simp [translate, add_right_comm]
    simpa [translate, add_right_comm] using (hmap.closure (translate_cont _)) horb

end NilBohr.Alweiss
