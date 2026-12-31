module

public import PMix.CapSplit
public import PMix.Balance

/-! # Width cylinders and the event of seeing a prescribed loop -/
@[expose] public section
noncomputable section
open Matrix Finset MeasureTheory Set
open scoped Matrix ENNReal
namespace PMix.Rauzy

variable {k : ℕ} {x y : Fin k → ℝ}
  {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l W : List (Arrow (Fin k))}

def raw (l : List (Arrow (Fin k))) : Set (Fin k → ℝ) :=
  (product ℝ l *ᵥ ·) '' {y | ∀ i, 0 < y i}

theorem raw_nil (x : Fin k → ℝ) :
    x ∈ raw [] ↔ ∀ i, 0 < x i := by simp [raw,product]

theorem raw_cons (e : Arrow (Fin k)) (l : List (Arrow (Fin k))) :
    raw (e :: l) = (e.matrix ℝ *ᵥ ·) '' raw l := by
  simp only [raw,product,List.map_cons,List.prod_cons,Set.image_image,mulVec_mulVec]

theorem raw_append (l v : List (Arrow (Fin k))) :
    raw (l ++ v) = (product ℝ l *ᵥ ·) '' raw v := by
  simp only [raw,product,List.map_append,List.prod_append,Set.image_image,mulVec_mulVec]

theorem Walk.mem_raw (h : Walk p l q) :
    x ∈ raw l ↔ ∃ y, Widths l x y := by
  simp only [raw,Set.mem_image,Set.mem_ofPred,h.width_iff,eq_comm]

theorem Walk.raw_open (h : Walk p l q) : IsOpen (raw l) := by
  let A := product ℝ l
  have hu : IsUnit A.det := by unfold A; rw [h.det_product]; exact isUnit_one
  have hs : raw l = ⋂ i, {x | 0 < (A⁻¹ *ᵥ x) i} := by
    ext z
    rw [Set.mem_iInter]
    simp only [Set.mem_ofPred]
    constructor
    · rintro ⟨w,hw,rfl⟩
      change ∀ i, 0 < (A⁻¹ *ᵥ (A *ᵥ w)) i
      rw [mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec]
      exact hw
    · intro hz
      refine ⟨A⁻¹ *ᵥ z,hz,?_⟩
      change A *ᵥ (A⁻¹ *ᵥ z) = z
      rw [mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec]
  rw [hs]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
  exact (continuous_apply i).comp ((Matrix.toLin' A⁻¹).continuous_of_finiteDimensional)

def seen (r : Rows (Fin k)) (W : List (Arrow (Fin k))) (p : Rows (Fin k)) :
    Set (Fin k → ℝ) :=
  ⋃ l, ⋃ _ : Walk p l r, raw (l ++ W)

theorem mem_seen : x ∈ seen r W p ↔ ∃ l, Walk p l r ∧ x ∈ raw (l ++ W) := by
  simp only [seen,Set.mem_iUnion,exists_prop]

theorem Walk.seen_open (h : Walk r W r) (p : Rows (Fin k)) : IsOpen (seen r W p) :=
  isOpen_iUnion (fun _ ↦ isOpen_iUnion fun hw ↦ (hw.append h).raw_open)

theorem raw_subset_seen (r : Rows (Fin k)) (W : List (Arrow (Fin k))) :
    raw W ⊆ seen r W r := fun _ hx ↦ mem_seen.mpr ⟨[],.nil _,hx⟩

theorem Step.seen_pulls (he : Step p e q) :
    Pulls e (seen r W q) (seen r W p) := by
  intro z hz _
  obtain ⟨v,hv,hz⟩ := mem_seen.mp hz
  apply mem_seen.mpr
  refine ⟨_,.cons he hv,?_⟩
  rw [List.cons_append,raw_cons]
  exact mem_image_of_mem _ hz

theorem Step.seen_or_pulls (he : Step p e q) :
    Pulls e (seen r W q ∪ raw l) (seen r W p ∪ raw (e::l)) := by
  rintro z (hz|hz) hp
  · exact Or.inl (he.seen_pulls _ hz hp)
  · rw [raw_cons]
    exact Or.inr (mem_image_of_mem _ hz)

end PMix.Rauzy
