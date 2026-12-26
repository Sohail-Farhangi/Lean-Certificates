module

public import IET.SplitRight
public import IET.SplitEncodedMoves

/-! # Right-equivariance of chart tags and normalized sections -/

@[expose] public section
noncomputable section
namespace IET.Split.Frames.Generic.Right

open Matrix
variable {ι κ K E : Type*} [Field K] [Field E] [Algebra K E]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {G : Generic ι κ K E} {σ : K ≃+* K} {τ : E ≃+* E}
  {T : Matrix ι κ K → Matrix ι κ K}
  {W V : Submodule K (Matrix ι κ K)} {p q : Matrix ι κ K}

local notation "γ" => algebraMap K E

theorem tags (h : G.Right σ τ T) (he : ∀ v, v - p ∈ W ↔ T v - q ∈ V) (i : Tag ι κ) :
    τ ((G.affineObject W p).Y i) = (G.affineObject V q).Y i := by
  have hn := normQ_natural _ _ _ (h.chart he)
  rcases i with (⟨i,j⟩|⟨⟨i,j⟩,⟨k,l⟩⟩)
  · have hp : T p - q ∈ V := (he _).mp (by rw [sub_self]; exact zero_mem _)
    have ht := G.mem_chart hp
    rw [G.twist_sub,← h.twist,← (normQ_chart _).ker,map_sub,sub_eq_zero,hn] at ht
    exact congrArg (fun z => z i j) ht
  · have hs : (single i j (1 : E)).map τ = single i j 1 := by
      ext; simp [single_apply,apply_ite τ]
    have ht := hn (single i j 1)
    rw [hs] at ht
    exact congrArg (fun z => z k l) ht.symm

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem push {I : Type*} {a b : I → E}
    (hc : ∀ c, τ (γ c) = γ (σ c)) (ha : ∀ i, τ (a i) = b i) (z : E)
    (hz : z ∈ IntermediateField.adjoin K (Set.range a)) :
    τ z ∈ IntermediateField.adjoin K (Set.range b) := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [ha]
    exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  | algebraMap c => rw [hc]; exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact IntermediateField.add_mem _ hx hy
  | inv x _ hx => rw [map_inv₀]; exact IntermediateField.inv_mem _ hx
  | mul x y _ _ hx hy => rw [map_mul]; exact IntermediateField.mul_mem _ hx hy

theorem ground (h : G.Right σ τ T) (he : ∀ v, v - p ∈ W ↔ T v - q ∈ V)
    (z : E) :
    τ z ∈ G.ground (normQ (G.chart V)) q ↔ z ∈ G.ground (normQ (G.chart W)) p := by
  refine ⟨?_,push h.base (h.tags he) z⟩
  intro hz
  have hc (c : K) : τ.symm (γ c) = γ (σ.symm c) := by
    rw [τ.symm_apply_eq,h.base,σ.apply_symm_apply]
  have ha (i) : τ.symm ((G.affineObject V q).Y i) = (G.affineObject W p).Y i :=
    τ.symm_apply_eq.mpr (h.tags he i).symm
  have hm := push hc ha _ hz
  rw [τ.symm_apply_apply] at hm
  exact hm

theorem affine (h : G.Right σ τ T) (he : ∀ v, v - p ∈ W ↔ T v - q ∈ V)
    (v : Matrix ι κ K) (c : K) : T v - σ c • q ∈ V ↔ v - c • p ∈ W := by
  have hp : T p - q ∈ V := (he _).mp (by rw [sub_self]; exact zero_mem _)
  have hc : σ c • T p - σ c • q ∈ V := by
    rw [← smul_sub]
    exact V.smul_mem _ hp
  rw [← h.direction he,h.sub,h.smul]
  exact ⟨fun hm => by simpa only [sub_sub_sub_cancel_right] using V.sub_mem hm hc,
    fun hm => by simpa only [sub_add_sub_cancel] using V.add_mem hm hc⟩

theorem moves (h : G.Right σ τ T) (he : ∀ v, v - p ∈ W ↔ T v - q ∈ V) :
    Object.Moves (G.affineObject W p) (G.affineObject V q) σ τ := by
  have ht (v : Matrix ι κ K) (c : K) :
      (T v,σ c) ∈ (G.affineObject V q).D ↔ (v,c) ∈ (G.affineObject W p).D := by
    rw [G.mem_affine,G.mem_affine]
    simp only [h.affine he,← h.twist,Matrix.map_apply,h.ground he]
  refine ⟨h.base,h.tags he,?_,?_⟩
  · rintro ⟨v,c⟩ hv
    exact ⟨_,(ht v c).mpr hv,rfl,fun i => congrArg (fun z => z i.1 i.2) (h.twist v).symm⟩
  · rintro ⟨w,d⟩ hw
    obtain ⟨v,rfl⟩ := h.onto w
    obtain ⟨c,rfl⟩ := σ.surjective d
    exact ⟨_,(ht v c).mp hw,rfl,fun i => congrArg (fun z => z i.1 i.2) (h.twist v).symm⟩

end IET.Split.Frames.Generic.Right
end
