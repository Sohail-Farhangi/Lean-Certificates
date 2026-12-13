module

public import Szemeredi.Simplex

/-! # The exact simplex envelope at uniformity one -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Szemeredi.Simplex

variable (H : Graph 1)

def rowEdges (i : Fin 2) : Finset (Fin 1 → Fin H.n) := by
  classical
  exact Finset.univ.filter fun y => (i,y) ∈ H.edges

def rowDensity (i : Fin 2) := (rowEdges H i).card / (H.n : ℝ)

theorem rowDensity_nonneg (i : Fin 2) : 0 ≤ rowDensity H i := by unfold rowDensity; positivity

theorem row_mem (i : Fin 2) (y) : y ∈ rowEdges H i ↔ (i,y) ∈ H.edges := by simp [rowEdges]

def splitPair (x : Fin 2 → Fin H.n) := (x ∘ (0 : Fin 2).succAbove,x ∘ (1 : Fin 2).succAbove)

def joinPair (y : (Fin 1 → Fin H.n) × (Fin 1 → Fin H.n)) : Fin 2 → Fin H.n :=
  Fin.cases (y.2 0) y.1

theorem split_join (y) : splitPair H (joinPair H y) = y := by
  apply Prod.ext <;> apply funext <;> rw [Fin.forall_fin_one] <;> rfl

theorem join_split (x) : joinPair H (splitPair H x) = x := by
  apply funext
  rw [Fin.forall_fin_two]
  exact ⟨rfl,rfl⟩

theorem one_simplex (x) :
    x ∈ simplices H ↔ splitPair H x ∈ rowEdges H 0 ×ˢ rowEdges H 1 := by
  rw [Finset.mem_product,row_mem,row_mem]
  simp [simplices,Fin.forall_fin_two,splitPair,face]

theorem one_t : t H = rowDensity H 0 * rowDensity H 1 := by
  have h : (simplices H).card = (rowEdges H 0 ×ˢ rowEdges H 1).card := by
    apply Finset.card_bij' (fun x _ => splitPair H x) (fun y _ => joinPair H y)
    · exact fun x hx => (one_simplex H x).mp hx
    · intro y hy
      rw [one_simplex,split_join]
      exact hy
    · exact fun x _ => join_split H x
    · exact fun y _ => split_join H y
  rw [t,h,Finset.card_product,Nat.cast_mul,rowDensity,rowDensity,div_mul_div_comm]
  simp [pow_two]

theorem one_le_row (i) : d H ≤ rowDensity H i := by
  let e : (Fin 1 → Fin H.n) ↪ Edge 1 H.n := ⟨fun y => (i,y),fun _ _ he => congrArg Prod.snd he⟩
  have hc : covers H ((rowEdges H i).map e) := by
    intro x hx
    exact ⟨i,Finset.mem_map.mpr ⟨_,(row_mem H i _).mpr ((Finset.mem_filter.mp hx).2 i),rfl⟩⟩
  have h : (rowEdges H i).card ∈ costs H := ⟨_,hc,Finset.card_map e⟩
  rw [d,pow_one,rowDensity]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sInf_le h) (Nat.cast_nonneg _)

theorem one_d : d H = min (rowDensity H 0) (rowDensity H 1) := by
  apply le_antisymm (le_min (one_le_row H _) (one_le_row H _))
  obtain ⟨D,hD,hc⟩ := Nat.sInf_mem (show (costs H).Nonempty from ⟨_,feasible _⟩)
  have hh : ∃ i, ∀ y ∈ rowEdges H i, (i,y) ∈ D := by
    by_contra! h
    obtain ⟨a,ha,ha'⟩ := h 0
    obtain ⟨b,hb,hb'⟩ := h 1
    have hs : joinPair H (a,b) ∈ simplices H := by
      rw [one_simplex,split_join]
      exact Finset.mem_product.mpr ⟨ha,hb⟩
    have hx := Fin.exists_fin_two.mp (hD _ hs)
    change (0,(splitPair H (joinPair H (a,b))).1) ∈ D ∨
      (1,(splitPair H (joinPair H (a,b))).2) ∈ D at hx
    rw [split_join] at hx
    exact hx.elim ha' hb'
  obtain ⟨i,hi⟩ := hh
  have he : min (rowDensity H 0) (rowDensity H 1) ≤ rowDensity H i :=
    (Fin.forall_fin_two (p := fun i => min (rowDensity H 0) (rowDensity H 1) ≤
      rowDensity H i)).mpr ⟨min_le_left _ _,min_le_right _ _⟩ i
  refine he.trans ?_
  let e : (Fin 1 → Fin H.n) ↪ Edge 1 H.n := ⟨fun y => (i,y),fun _ _ he => congrArg Prod.snd he⟩
  have hs : (rowEdges H i).map e ⊆ D := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    exact hi y hy
  have hle := Finset.card_le_card hs
  rw [Finset.card_map,hc] at hle
  rw [d,pow_one,rowDensity]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)

theorem one_square : d H ^ 2 ≤ t H := by
  rw [pow_two,one_t]
  exact mul_le_mul (one_le_row H _) (one_le_row H _) (d_nonneg H) (rowDensity_nonneg H _)

theorem rational_graph (n m : ℕ) (hn : 0 < n) (hm : m ≤ n) :
    ∃ H : Graph 1, d H = m / (n:ℝ) ∧ t H = (m / (n:ℝ))^2 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (Fin 1 → Fin n) by simpa using hm)
  let s := Finset.univ.map e
  let G : Graph 1 := ⟨n,hn,Finset.univ ×ˢ s⟩
  have he (i) : rowEdges G i = s := by
    ext y
    rw [row_mem]
    simp [G]
  have h (i) : rowDensity G i = m / (n:ℝ) := by
    rw [rowDensity,he]
    simp [s,G]
  exact ⟨G,by rw [one_d,h,h,min_self],by rw [one_t,h,h,pow_two]⟩

theorem square_lower {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) : v^2 ≤ envelope 1 v := by
  refine le_csSup (bounded hv') ⟨2*v,by positivity,-v^2,fun H => ?_,by ring⟩
  nlinarith [one_square H,sq_nonneg (d H-v)]

theorem rational_approx {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ∃ H : ℕ → Graph 1, Tendsto (fun n => d (H n)) atTop (𝓝 v) ∧
      ∀ n, t (H n) = d (H n)^2 := by
  let b := fun n : ℕ => (n:ℝ)+1
  let r := fun n => ⌊v*b n⌋₊
  have hb (n) : 0 < b n := by unfold b; positivity
  have hr (n) : r n ≤ n+1 := by
    apply Nat.floor_le_of_le
    rw [Nat.cast_add,Nat.cast_one]
    exact mul_le_of_le_one_left (hb n).le hv'
  choose H hd ht using fun n => rational_graph (n+1) (r n) (by omega) (hr n)
  refine ⟨H,?_,fun n => by rw [hd,ht]⟩
  have hzero : Tendsto (fun n => 1/b n) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := (tendsto_const_nhds (x := v)).sub hzero
  simp only [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · rw [hd,Nat.cast_add,Nat.cast_one,sub_le_iff_le_add,← add_div,le_div_iff₀ (hb n)]
    exact (Nat.lt_floor_add_one _).le
  rw [hd,Nat.cast_add,Nat.cast_one,div_le_iff₀ (hb n)]
  exact Nat.floor_le (mul_nonneg hv (hb n).le)

theorem envelope_one {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) : envelope 1 v = v^2 := by
  refine le_antisymm (csSup_le ?_ ?_) (square_lower hv hv')
  · exact ⟨0,0,le_rfl,0,fun G => by simpa using t_nonneg G,by simp⟩
  rintro _ ⟨a,_,b,h,rfl⟩
  obtain ⟨G,hg,he⟩ := rational_approx hv hv'
  refine le_of_tendsto_of_tendsto' ((hg.const_mul a).add_const b) (hg.pow 2) fun n => ?_
  exact (h (G n)).trans (he n).le

end Szemeredi.Simplex
