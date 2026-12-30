module

public import Sharp.Recurrence
public import Sharp.Limit
public import Sharp.Catalogue

/-! # From blocks to recurrence in probability spaces -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter Topology

namespace Sharp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem Block.max_edge (b : Block) (U : Cube b.n → Set X) (μ : Measure X) :
    ∃ x y, distH x y = b.d ∧
      ∀ u v, distH u v = b.d → μ.real (U u ∩ U v) ≤ μ.real (U x ∩ U y) := by
  have h : (edges b.n b.d).Nonempty :=
    card_pos.mp ((ed_count b.n b.d).symm ▸
      Nat.mul_pos (pow_pos (by decide) _) (Nat.choose_pos b.dn.le) : 0 < #(edges b.n b.d))
  obtain ⟨⟨x,y⟩,hxy,hmax⟩ := exists_max_image _ (fun z => μ.real (U z.1 ∩ U z.2)) h
  exact ⟨x,y,mem_edges.mp hxy,fun u v huv => hmax (u,v) (mem_edges.mpr huv)⟩

theorem returns_blocks {s a : ℝ} (hs : 2 < s) (ha : 0 < a)
    {I : Type*} {R : Set I} {c : I → ℝ}
    (U : ∀ i, Cube (blockAt i).n → Set X)
    (hm : ∀ i v, MeasurableSet (U i v))
    (hd : ∀ i v, μ.real (U i v) = a)
    (hesc : ∀ F : Set I, F.Finite → ∀ᶠ i in atTop, s < tag i →
      ∀ x y, distH x y = (blockAt i).d → ∃ r ∈ R, r ∉ F ∧
        c r = μ.real (U i x ∩ U i y)) :
    Returns R c (a^s) := by
  obtain ⟨i,hi,hl,hp,he⟩ := catalogue_limit hs
  choose x y hxy hmax using fun j => (blockAt (i j)).max_edge (U (i j)) μ
  let M := fun j => μ.real (U (i j) (x j) ∩ U (i j) (y j))
  intro u hu F hf
  have ht : ∀ᶠ j in atTop, u < M j :=
    tensor_eventually ha hp he (fun _ => measureReal_nonneg)
      (fun j => (blockAt (i j)).tensor (hm _) (hd _) (hmax j)) hu
  obtain ⟨j,hj,he'⟩ := (ht.and (hi.eventually (hesc F hf))).exists
  obtain ⟨r,hr,hf',e⟩ := he' (hl j) _ _ (hxy j)
  exact ⟨r,hr,hf',by rw [e]; exact hj⟩

end Sharp
