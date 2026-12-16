module

public import NilBohr.HKMCriterion

/-!
# The discrepancy of a configuration

We use the sign convention that discrepancy is the correction required
at the top vertex. Its graph is closed, and it is additive for gluing
in every direction.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {T : X ≃ₜ X}

theorem stack_cont : Continuous (fun p : V n X × V n X => stack p.1 p.2) := by
  apply continuous_pi
  intro s
  by_cases hs : 0 ∈ s
  · simp only [stack,hs,↓reduceIte]
    exact (continuous_apply _).comp continuous_snd
  · simp only [stack,hs,↓reduceIte]
    exact (continuous_apply _).comp continuous_fst

theorem adjacent_right {a b : V n X} (h : Adjacent T a b) : b ∈ Q T (Fin n) := by
  have hh := lower_Q T ((adjacent_iff T b a).mp h.swap)
  rwa [lo_stack] at hh

variable [CompactSpace X] [T2Space X] [Nonempty X] {H : FiniteOrder T d}

omit [CompactSpace X] [T2Space X] [Nonempty X] in
theorem modify_stack (β γ : V n (FiberGroup H)) (u v : V n X) :
    modify (stack β γ) (stack u v) = stack (modify β u) (modify γ v) := by
  funext s
  by_cases h : 0 ∈ s <;> simp [modify,stack,h]

/-- A correction at a single vertex. -/
def Repairs (H : FiniteOrder T d) (v : V (d+1) X) (a : FiberGroup H) : Prop :=
  modify (delta Finset.univ a) v ∈ Q T (Fin (d+1))

theorem repairs_closed (H : FiniteOrder T d) :
    IsClosed {p : V (d+1) X × FiberGroup H | Repairs H p.1 p.2} := by
  have h : Continuous (fun a : FiberGroup H => delta (Finset.univ : Vertex (d+1)) a) := by
    apply continuous_pi
    intro s
    by_cases hs : s = Finset.univ
    · simp only [delta,hs,↓reduceIte]
      exact continuous_id
    · simp only [delta,hs,↓reduceIte]
      exact continuous_const
  exact isClosed_closure.preimage ((modify_cont (n := d+1) (H := H)).comp
    ((h.comp continuous_snd).prodMk continuous_fst))

theorem repairs_iff {v : V (d+1) X} (a : FiberGroup H) :
    Repairs H v a ↔ ∃ β : V (d+1) (FiberGroup H), signed β = a ∧
      modify β v ∈ Q T (Fin (d+1)) := by
  constructor
  · exact fun h => ⟨delta Finset.univ a,signed_delta a,h⟩
  · rintro ⟨β,rfl,hb⟩
    have he : signed (delta Finset.univ (signed β) - β) = 0 := by
      rw [signed_sub,signed_delta,sub_self]
    have h := modify_signed _ he hb
    rw [← modify_add,sub_add_cancel] at h
    exact h

namespace Repairs

variable {v : V (d+1) X} {a b : FiberGroup H}

theorem unique (ha : Repairs H v a) (hb : Repairs H v b) : a = b := by
  have hg : signed (delta (Finset.univ : Vertex (d+1)) a - delta Finset.univ b) = 0 := by
    apply (modify_iff _ _ hb).mp
    rw [← modify_add,sub_add_cancel]
    exact ha
  rwa [signed_sub,signed_delta,signed_delta,sub_eq_zero] at hg

theorem zero (hv : v ∈ Q T (Fin (d+1))) : Repairs H v 0 :=
  (repairs_iff _).mpr ⟨0,signed_zero,hv⟩

theorem eq_zero (ha : Repairs H v a) : a = 0 ↔ v ∈ Q T (Fin (d+1)) := by
  refine ⟨?_,fun h => ha.unique (zero h)⟩
  intro he
  subst a
  have he : delta (Finset.univ : Vertex (d+1)) (0 : FiberGroup H) = 0 := by
    funext s
    simp [delta]
  unfold Repairs at ha
  rwa [he,modify_zero] at ha

theorem adjust (ha : Repairs H v a) (β : V (d+1) (FiberGroup H)) :
    Repairs H (modify β v) (a - signed β) := by
  refine (repairs_iff _).mpr ⟨delta Finset.univ a - β,by rw [signed_sub,signed_delta],?_⟩
  rw [← modify_add,sub_add_cancel]
  exact ha

theorem permute (ha : Repairs H v a) (σ : Equiv.Perm (Fin (d+1))) :
    Repairs H (v ∘ reindex σ) a :=
  (repairs_iff _).mpr ⟨delta Finset.univ a ∘ reindex σ,
    (signed_reindex _ _).trans (signed_delta a),map_cube T (reindex_cube σ) ha⟩

theorem stack_iff (u w : V d X) :
    Repairs H (stack u w) a ↔ Adjacent T u (modify (delta Finset.univ a) w) := by
  rw [adjacent_iff,Repairs,← lift_delta,modify_stack,modify_zero]

theorem glue {u w z : V d X} (ha : Repairs H (stack u w) a) (hb : Repairs H (stack w z) b) :
    Repairs H (stack u z) (a+b) := by
  have hdup := modify_repeats 0 (Repeats.stack (delta (Finset.univ : Vertex d) a))
    ((adjacent_iff _ _ _).mp ((stack_iff _ _).mp hb))
  have he : delta (Finset.univ : Vertex d) a + delta Finset.univ b =
      delta Finset.univ (a+b) := by
    funext s
    by_cases hs : s = Finset.univ <;> simp [delta,hs]
  rw [modify_stack,← modify_add,he] at hdup
  exact (stack_iff _ _).mpr (Adjacent.glue H.minimal (distal_of_order H.order)
    ((stack_iff _ _).mp ha) ((adjacent_iff _ _ _).mpr hdup))

/-- Glue configurations with respect to arbitrary axis i. -/
theorem concatenate {u w z : V (d+1) X} (i : Fin (d+1))
    (ha : Repairs H u a) (hb : Repairs H w b)
    (hl : ∀ s, i ∉ s → z s = u s)
    (hr : ∀ s, i ∈ s → z s = w s)
    (hm : ∀ s, i ∉ s → u (insert i s) = w s) :
    Repairs H z (a+b) := by
  let σ := Equiv.swap (0 : Fin (d+1)) i
  have hnot (s : Vertex d) : i ∉ reindex σ (s.map (Fin.succEmb d)) := by
    simp [reindex,σ]
  have hhi (s : Vertex d) : reindex σ (insert 0 (s.map (Fin.succEmb d))) =
      insert i (reindex σ (s.map (Fin.succEmb d))) := by simp [reindex,σ]
  have he : hi (u ∘ reindex σ) = lo (w ∘ reindex σ) := by
    funext s
    rw [hi,lo,comp_apply,comp_apply,hhi,hm _ (hnot s)]
  have hleft : lo (z ∘ reindex σ) = lo (u ∘ reindex σ) :=
    funext fun s => hl _ (hnot s)
  have hright : hi (z ∘ reindex σ) = hi (w ∘ reindex σ) := by
    funext s
    rw [hi,hi,comp_apply,comp_apply,hhi,hr _ (Finset.mem_insert_self _ _)]
  have h : Repairs H (z ∘ reindex σ) (a+b) := by
    have h₁ := ha.permute σ
    have h₂ := hb.permute σ
    rw [← stack_layers (u ∘ reindex σ),he] at h₁
    rw [← stack_layers (w ∘ reindex σ)] at h₂
    rw [← stack_layers (z ∘ reindex σ),hleft,hright]
    exact h₁.glue h₂
  have hback : (z ∘ reindex σ) ∘ reindex σ.symm = z :=
    funext fun s => congrArg z (reindex_symm σ s)
  exact hback ▸ h.permute σ.symm

end Repairs


/-- Repairability is equivalent to being a cube in the quotient. Here
the quotient relation is used directly, without choosing a carrier. -/
theorem repairable_iff (H : FiniteOrder T d) (v : V (d+1) X) :
    (∃ a, Repairs H v a) ↔ ∃ u ∈ Q T (Fin (d+1)), ∀ s, Face.Rel T d (u s) (v s) := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,ha,fun s => (delta Finset.univ a s).toMul.same _⟩
  · rintro ⟨u,hu,h⟩
    let β := fun s => Additive.ofMul (Vertical.move H (h s))
    have he : modify β v = u := funext fun s => Vertical.move_self H (h s)
    exact ⟨_,(repairs_iff _).mpr ⟨β,rfl,he.symm ▸ hu⟩⟩

/-- A total extension of the discrepancy, used only on its natural domain. -/
noncomputable def discrepancy (H : FiniteOrder T d) (v : V (d+1) X) : FiberGroup H :=
  Classical.epsilon (Repairs H v)

theorem discrepancy_spec {v : V (d+1) X} (h : ∃ a, Repairs H v a) :
    Repairs H v (discrepancy H v) := Classical.epsilon_spec h

theorem discrepancy_cont (H : FiniteOrder T d) :
    ContinuousOn (discrepancy H) {v | ∃ a, Repairs H v a} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_of_isClosed_graph
  let D := {v | ∃ a, Repairs H v a}
  let g := fun p : D × FiberGroup H => (p.1.val,p.2)
  have hc : Continuous g := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have he : (D.domRestrict (discrepancy H)).graph =
      g ⁻¹' {p | Repairs H p.1 p.2} := by
    ext p
    change discrepancy H p.1.val = p.2 ↔ Repairs H p.1.val p.2
    exact ⟨fun hh => hh ▸ discrepancy_spec p.1.2,fun h => (discrepancy_spec p.1.2).unique h⟩
  rw [he]
  exact (repairs_closed H).preimage hc

end NilBohr.HKM
