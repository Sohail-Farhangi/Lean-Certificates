module

public import NilBohr.RegionalPairs

/-!
# The metric definition of higher regional proximality

For a compact metric space we identify the simultaneous-limit
formulation with the arbitrarily-small-distance formulation.
-/

@[expose] public section

namespace NilBohr

open Function Set FiberRecurrence Face

variable {X : Type} [MetricSpace X] [CompactSpace X]

/-- The usual metric formulation, with integer times and all nonempty
vertices required simultaneously. -/
def MetricRegionalPair (T : X ≃ₜ X) (x y : X) : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ u v : X, ∃ w : Fin n → ℤ,
    dist u x < ε ∧ dist v y < ε ∧ ∀ s : Finset (Fin n), s.Nonempty →
      dist ((T ^ (∑ i ∈ s, w i)) u) ((T ^ (∑ i ∈ s, w i)) v) < ε

theorem metricRegionalPair_iff (T : X ≃ₜ X) (x y : X) :
    MetricRegionalPair T x y ↔ RegionallyProximalAllOrders T x y := by
  have hbase (n : ℕ) (w : Fin n → ℤ) (u : X) : face T w (fun _ => u) ∅ = u := by
    change (T ^ (∑ i ∈ (∅ : Finset (Fin n)), w i)) u = u
    simp
  constructor
  · intro h n
    let B := {z : V n X × V n X | ∃ u v : X, ∃ w : Fin n → ℤ,
      z = (face T w (fun _ => u), face T w (fun _ => v))}
    let C := fun ε : {r : ℝ // 0 < r} => {z : V n X × V n X |
      z ∈ closure B ∧ dist (z.1 ∅) x ≤ ε.val ∧ dist (z.2 ∅) y ≤ ε.val ∧
        ∀ s : Finset (Fin n), s.Nonempty → dist (z.1 s) (z.2 s) ≤ ε.val}
    have hC (ε) : IsClosed (C ε) := by
      change IsClosed (closure B ∩ ({z : V n X × V n X | dist (z.1 ∅) x ≤ ε.val} ∩
        ({z : V n X × V n X | dist (z.2 ∅) y ≤ ε.val} ∩
        {z : V n X × V n X | ∀ s : Finset (Fin n), s.Nonempty → dist (z.1 s) (z.2 s) ≤ ε.val})))
      refine isClosed_closure.inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
      · exact isClosed_le (((continuous_apply _).comp continuous_fst).dist continuous_const)
          continuous_const
      · exact isClosed_le (((continuous_apply _).comp continuous_snd).dist continuous_const)
          continuous_const
      · exact forall_closed fun s => forall_closed fun _ =>
          isClosed_le (((continuous_apply s).comp continuous_fst).dist
            ((continuous_apply s).comp continuous_snd)) continuous_const
    have hn (ε) : (C ε).Nonempty := by
      obtain ⟨u,v,w,hu,hv,hw⟩ := h n ε.val ε.prop
      refine ⟨(face T w (fun _ => u), face T w (fun _ => v)),
        subset_closure ⟨u,v,w,rfl⟩, ?_, ?_, fun s hs => (hw s hs).le⟩
      · simpa only [hbase] using hu.le
      · simpa only [hbase] using hv.le
    have hd : Directed (· ⊇ ·) C := by
      have hsub (ε δ) (hh : ε ≤ δ) : C ε ⊆ C δ :=
        fun _ hz => ⟨hz.1, hz.2.1.trans hh, hz.2.2.1.trans hh,
          fun s hs => (hz.2.2.2 s hs).trans hh⟩
      intro ε δ
      rcases le_total ε δ with hle | hle
      · exact ⟨ε,Subset.rfl,hsub _ _ hle⟩
      · exact ⟨δ,hsub _ _ hle,Subset.rfl⟩
    let : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, one_pos⟩⟩
    obtain ⟨⟨a,b⟩,hh⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      C hd hn (fun ε => (hC ε).isCompact) hC
    have hz := mem_iInter.mp hh
    exact ⟨a,b,eq_of_forall_dist_le fun ε he => (hz ⟨ε,he⟩).2.1,
      eq_of_forall_dist_le fun ε he => (hz ⟨ε,he⟩).2.2.1,
      fun s hs => eq_of_forall_dist_le fun ε he => (hz ⟨ε,he⟩).2.2.2 s hs,
      (hz ⟨1,one_pos⟩).1⟩
  · intro h n ε hε
    obtain ⟨a,b,hx,hy,he,hcl⟩ := h n
    let F := fun s : {s : Finset (Fin n) // s.Nonempty} =>
      {z : V n X × V n X | dist (z.1 s.val) (z.2 s.val) < ε}
    let U := {z : V n X × V n X | dist (z.1 ∅) x < ε} ∩
      {z : V n X × V n X | dist (z.2 ∅) y < ε} ∩ ⋂ s, F s
    have ho : IsOpen U := by
      refine IsOpen.inter (IsOpen.inter ?_ ?_) (isOpen_iInter_of_finite fun s => ?_)
      · exact isOpen_lt (((continuous_apply _).comp continuous_fst).dist continuous_const)
          continuous_const
      · exact isOpen_lt (((continuous_apply _).comp continuous_snd).dist continuous_const)
          continuous_const
      · exact isOpen_lt (((continuous_apply s.val).comp continuous_fst).dist
          ((continuous_apply s.val).comp continuous_snd)) continuous_const
    have hu : (a,b) ∈ U := by
      refine ⟨⟨?_,?_⟩,mem_iInter.mpr fun s => ?_⟩
      · change dist (a ∅) x < ε
        rwa [hx,dist_self]
      · change dist (b ∅) y < ε
        rwa [hy,dist_self]
      · change dist (a s.val) (b s.val) < ε
        rwa [he _ s.prop,dist_self]
    obtain ⟨_, ⟨⟨hu,hv⟩,hw⟩, u,v,w,rfl⟩ := mem_closure_iff.mp hcl U ho hu
    exact ⟨u,v,w,by simpa only [mem_ofPred_eq,hbase] using hu,
      by simpa only [mem_ofPred_eq,hbase] using hv,fun s hs => mem_iInter.mp hw ⟨s,hs⟩⟩

theorem MetricRegionalPair.finiteSumsTo {T : X ≃ₜ X} {x y : X}
    (h : MetricRegionalPair T x y) (hm : ForwardMinimal T) : FiniteSumsTo T x y :=
  (((metricRegionalPair_iff T x y).mp h).facePair hm).finiteSumsTo hm

end NilBohr
