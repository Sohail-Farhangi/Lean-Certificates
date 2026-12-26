module

public import IET.SplitChart

/-! # Left translations preserve the field of the affine chart -/

@[expose] public section
noncomputable section
namespace IET.Split.Frames

open Matrix
variable {ι κ K E : Type*} [Field K] [Field E] [Algebra K E]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "γ" => algebraMap K E

omit [Algebra K E] in
theorem inv_map (f : K →+* E) (A : Matrix ι ι K) (ha : IsUnit A.det) :
    (A⁻¹).map f = (A.map f)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul,A.nonsing_inv_mul ha,Matrix.map_one _ (map_zero _) (map_one _)]

omit [DecidableEq ι] [DecidableEq κ] in
def both (A : Matrix ι ι K) (B : Matrix κ κ K) : Module.End E (Matrix ι κ E) where
  toFun z := A.map γ * z * B.map γ
  map_add' _ _ := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

omit [DecidableEq ι] [DecidableEq κ] in
theorem both_comm (A : Matrix ι ι K) (B : Matrix κ κ K) (L : IntermediateField K E)
    (P : E →ₗ[L] E) (z : Matrix ι κ E) :
    (both A B z).map P = both A B (z.map P) := by
  change (A.map γ * z * B.map γ).map P = A.map γ * z.map P * B.map γ
  have hc (x : E) (c : K) : P (γ c * x) = γ c * P x := map_smul P (algebraMap K L c) x
  have hl : (A.map γ * z).map P = A.map γ * z.map P := by
    ext; simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,hc]
  rw [← hl]
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm,hc,mul_comm,map_sum]

namespace Generic
variable {G : Generic ι κ K E} {τ : E ≃+* E}

structure Left (G : Generic ι κ K E) (τ : E ≃+* E) (A : Matrix ι ι K) (B : Matrix κ κ K) :
    Prop where
  ha : IsUnit A.det
  hb : IsUnit B.det
  fix : ∀ c : K, τ (γ c) = γ c
  a : G.a.map τ = A.map γ * G.a
  b : G.b.map τ = B.map γ * G.b

namespace Left
variable {A : Matrix ι ι K} {B : Matrix κ κ K}

theorem symm (h : G.Left τ A B) : G.Left τ.symm A⁻¹ B⁻¹ := by
  refine ⟨A.isUnit_nonsing_inv_det h.ha,B.isUnit_nonsing_inv_det h.hb,
    fun c => τ.symm_apply_eq.mpr (h.fix c).symm,?_,?_⟩
  · have he : (A.map γ).map τ.symm = A.map γ := by
      ext; exact τ.symm_apply_eq.mpr (h.fix _).symm
    have h' := congrArg (fun z => z.map τ.symm) h.a
    have hid : (G.a.map τ).map τ.symm = G.a := by ext; exact τ.symm_apply_apply _
    rw [hid,Matrix.map_mul,he] at h'
    calc G.a.map τ.symm = (A⁻¹).map γ * (A.map γ * G.a.map τ.symm) := by
            rw [← Matrix.mul_assoc,← Matrix.map_mul,A.nonsing_inv_mul h.ha,
              Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
         _ = _ := by rw [← h']
  · have he : (B.map γ).map τ.symm = B.map γ := by
      ext; exact τ.symm_apply_eq.mpr (h.fix _).symm
    have h' := congrArg (fun z => z.map τ.symm) h.b
    have hid : (G.b.map τ).map τ.symm = G.b := by ext; exact τ.symm_apply_apply _
    rw [hid,Matrix.map_mul,he] at h'
    calc G.b.map τ.symm = (B⁻¹).map γ * (B.map γ * G.b.map τ.symm) := by
            rw [← Matrix.mul_assoc,← Matrix.map_mul,B.nonsing_inv_mul h.hb,
              Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
         _ = _ := by rw [← h']

theorem twist_map (h : G.Left τ A B) (v : Matrix ι κ K) :
    (G.twist v).map τ = both A B⁻¹ (G.twist v) := by
  have hv : (v.map γ).map τ = v.map γ := by ext; exact h.fix _
  have hi : (G.b⁻¹).map τ = (G.b.map τ)⁻¹ := inv_map τ.toRingHom _ G.hb
  change (G.a * v.map γ * G.b⁻¹).map τ = A.map γ * (G.a * v.map γ * G.b⁻¹) * (B⁻¹).map γ
  rw [Matrix.map_mul,Matrix.map_mul,h.a,hv,hi,h.b,Matrix.mul_inv_rev,inv_map γ B h.hb]
  simp only [Matrix.mul_assoc]

theorem bring (h : G.Left τ A B) (W : Submodule K (Matrix ι κ K))
    (z : Matrix ι κ E) (hz : z ∈ G.chart W) :
    (both A B⁻¹ z).map τ.symm ∈ G.chart W := by
  induction hz using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    have he : ((G.twist w).map τ).map τ.symm = G.twist w := by ext; exact τ.symm_apply_apply _
    rw [← h.twist_map,he]
    exact G.mem_chart hw
  | zero => rw [map_zero,Matrix.map_zero _ (map_zero _)]; exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add,Matrix.map_add _ (map_add _)]
    exact (G.chart W).add_mem hx hy
  | smul a x _ hx =>
    have he : (a • both A B⁻¹ x).map τ.symm = (τ.symm a) • (both A B⁻¹ x).map τ.symm := by
      ext; exact map_mul τ.symm _ _
    rw [map_smul,he]
    exact (G.chart W).smul_mem _ hx


theorem ground_mem [CharZero K] (h : G.Left τ A B) (W : Submodule K (Matrix ι κ K))
    (Q : Module.End E (Matrix ι κ E)) (hq : Chart (G.chart W) Q)
    (p : Matrix ι κ K) : ∀ x ∈ G.ground Q p, τ x ∈ G.ground Q p := by
  let L := G.ground Q p
  let u := G.twist p
  obtain ⟨P,hp,hr,-⟩ := average_exists L E
  let f : E →+ E := τ.symm.toAddMonoidHom.comp
    (P.toAddMonoidHom.comp τ.toAddMonoidHom)
  have he (c : E) (v : Matrix ι κ K) :
      (c • G.twist v).map f =
        (both A B⁻¹ (((τ c) • G.twist v).map P)).map τ.symm := by
    rw [← both_comm A B⁻¹ L P,map_smul,← h.twist_map]
    ext i k
    change τ.symm (P (τ (c * G.twist v i k))) = τ.symm (P (τ c * τ (G.twist v i k)))
    rw [map_mul]
  have hin (z : Matrix ι κ E) (hz : z ∈ G.chart W) : z.map f ∈ G.chart W := by
    suffices ∀ c : E, (c • z).map f ∈ G.chart W by simpa only [one_smul] using this 1
    induction hz using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨w,hw,rfl⟩ := hx
      intro c
      rw [he]
      exact h.bring W _ (hq.inv (G.ground_def Q p) P _ ((G.chart W).smul_mem _ (G.mem_chart hw)))
    | zero => intro c; rw [smul_zero,Matrix.map_zero _ (map_zero _)]; exact zero_mem _
    | add x y _ _ hx hy =>
      intro c
      rw [smul_add,Matrix.map_add _ (map_add _)]
      exact (G.chart W).add_mem (hx c) (hy c)
    | smul a x _ hx => intro c; rw [smul_smul]; exact hx _
  have hpu : u.map f - u ∈ G.chart W := by
    have hu := h.bring W _ (hq.affine (G.ground_def Q p) P hp (z := u)
      (by unfold u; rw [sub_self]; exact zero_mem _))
    have e1 : u.map f = (both A B⁻¹ (u.map P)).map τ.symm := by
      simpa only [map_one,one_smul] using he 1 p
    have e2 : (both A B⁻¹ u).map τ.symm = u := by
      rw [← h.twist_map]; ext; exact τ.symm_apply_apply _
    change (both A B⁻¹ (u.map P - u)).map τ.symm ∈ G.chart W at hu
    rwa [map_sub,map_minus,e2,← e1] at hu
  have h1 : f 1 = 1 := by
    change τ.symm (P (τ 1)) = _
    rw [map_one,show P 1 = 1 from hp 1,map_one]
  have hm (x : E) (hx : f x = x) : τ x ∈ L := by
    change τ.symm (P (τ x)) = x at hx
    obtain ⟨c,hc⟩ := hr (τ x)
    rw [← hc] at hx
    rw [← τ.symm_apply_eq.mp hx]
    exact c.property
  have hg (i) : τ (tag Q u i) ∈ L := by
    apply hm
    rcases i with (⟨i,k⟩|⟨⟨i,k⟩,⟨j,l⟩⟩)
    · rw [← hq.ker,map_sub,sub_eq_zero,hq.additive f hin] at hpu
      exact congrArg (fun z => z i k) hpu
    · have hs : (single i k (1 : E)).map f = single i k 1 := by
        ext; simp [single_apply,h1,apply_ite f]
      have h' := hq.additive f hin (single i k 1)
      rw [hs] at h'
      exact congrArg (fun z => z j l) h'.symm
  intro x hx
  change x ∈ IntermediateField.adjoin K (Set.range (tag Q u)) at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hg i
  | algebraMap c => rw [h.fix]; exact L.algebraMap_mem c
  | add x y _ _ hx hy => rw [map_add]; exact L.add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact L.inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact L.mul_mem hx hy

end Left
end Generic
end IET.Split.Frames
end
