module
public import Revision.Sole

/-! Uniform rigidity, in the product uniformity of the full two-sided shift. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


open UniformSpace
open scoped Uniformity

def Rigid {X : Type} [UniformSpace X] (T : X → X) :=
  ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
    ∀ U ∈ 𝓤 X, ∀ᶠ i in atTop, ∀ x, (x,T^[n i] x) ∈ U

variable {X : Set Ω} (C : Record X)

include C in
theorem entourage {U : Set (X × X)} (hU : U ∈ 𝓤 X) :
    ∃ δ > 0, ∀ x y : X, (∀ j, dist (y.val j) (x.val j) ≤ δ) → (x,y) ∈ U := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  let B := {p : ℝ × X × X | ∀ j, dist (p.2.2.val j) (p.2.1.val j) ≤ p.1} ∩
    Prod.snd ⁻¹' (interior U)ᶜ
  have hb : IsClosed B := by
    refine IsClosed.inter ?_ (isOpen_interior.isClosed_compl.preimage continuous_snd)
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le
      (((continuous_apply i).comp continuous_snd.snd.subtype_val).dist
        ((continuous_apply i).comp continuous_snd.fst.subtype_val)) continuous_fst
  have h0 : (0:ℝ) ∉ Prod.fst '' B := by
    rintro ⟨⟨_,x,y⟩,⟨hx,hy⟩,rfl⟩
    have h : y = x := Subtype.ext (funext fun j => dist_le_zero.mp (hx j))
    subst y
    exact hy (refl_mem_uniformity (interior_mem_uniformity hU))
  have hv : (Prod.fst '' B)ᶜ ∈ 𝓝[>] (0:ℝ) :=
    mem_nhdsWithin_of_mem_nhds ((isClosedMap_fst_of_compactSpace _ hb).isOpen_compl.mem_nhds h0)
  have hne : (Set.Ioi 0 ∩ (Prod.fst '' B)ᶜ).Nonempty :=
    Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin hv)
  obtain ⟨δ,hd,hδ⟩ := hne
  refine ⟨δ,hd,fun x y hx => ?_⟩
  by_contra hn
  exact hδ ⟨(δ,x,y),⟨hx,fun h => hn (interior_subset h)⟩,rfl⟩

theorem Record.coord (j d : ℕ) (hd : d ∈ C.D j) (x : X) (i : ℤ) :
    dist ((C.T (d-1:ℤ) x).val i) (x.val i) < err j := by
  have hv := C.back j d hd _ (C.inv (i-1) x.property)
  change dist (x.val (d+(i-1))) (x.val (1+(i-1))) < _ at hv
  rw [show (1:ℤ)+(i-1) = i by omega,show (d:ℤ)+(i-1) = i+(d-1) by omega] at hv
  exact hv

theorem Record.rigidity : Rigid (C.T 1) := by
  choose d hd using C.has
  refine ⟨fun j => d j - 1,tendsto_atTop_mono (fun j => Nat.le_sub_one_of_lt
    (C.late j _ (hd j))) tendsto_id,fun U hU => ?_⟩
  obtain ⟨δ,hδ,ht⟩ := entourage C hU
  filter_upwards [err_small.eventually (gt_mem_nhds hδ)] with j hj x
  apply ht
  intro i
  have hh (k : ℕ) : (C.T 1)^[k] x = C.T k x := by
    induction k with
    | zero => simp [C.T.zero]
    | succ k ih => rw [Function.iterate_succ_apply',ih,← C.T.add,Nat.cast_succ,add_comm]
  have h := C.late j _ (hd j)
  rw [hh,Nat.cast_sub (by omega : 1 ≤ d j),Nat.cast_one]
  exact ((C.coord j _ (hd j) x i).trans hj).le

end Katznelson.ZeroCase
end
