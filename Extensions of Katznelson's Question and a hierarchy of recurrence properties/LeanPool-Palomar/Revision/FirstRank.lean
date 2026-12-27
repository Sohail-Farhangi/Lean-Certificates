module
public import Revision.Rank

/-! Bohr recurrence rules out every rank-one presentation, not just a smaller presentation on the same base. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology
open Paper

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] {T : System X} {π : X → Y}
  {d : X → X → ℝ}

theorem small_distance (h : Continuous (Function.uncurry d))
    (hp : ∀ x y, x ≠ y → 0 < d x y)
    (x : X) {U : Set X} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y, d x y < ε → y ∈ U := by
  by_cases hn : Uᶜ.Nonempty
  · have hc : Continuous (d x) := h.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y,hy,hm⟩ := ho.isClosed_compl.isCompact.exists_isMinOn hn hc.continuousOn
    exact ⟨d x y,hp x y (by rintro rfl; exact hy hx),fun z hz =>
      of_not_not fun h' => hz.not_ge (hm (show z ∈ Uᶜ from h'))⟩
  exact ⟨1,one_pos,fun y _ => of_not_not fun hy => hn ⟨y,hy⟩⟩

omit [CompactSpace X] in
theorem diff_shrink (h : RelativeMetric T π d) (he : ∀ x y, π x = π y)
    (x : X) (ε : ℝ) :
    Diff {j : ℤ | d x (T j x) < ε} ⊆ {j : ℤ | d x (T j x) < ε+ε} := by
  rintro t ⟨a,ha,hb⟩
  change d x (T a x) < ε at ha
  change d x (T (a+t) x) < ε at hb
  change d x (T t x) < _
  rw [← h.isom a _ _ (he _ _),← T.add]
  apply (h.triangle _ x _ (he _ _) (he _ _)).trans_lt
  rw [h.symm _ x (he _ _)]
  exact add_lt_add ha hb

theorem bohr_rank_one {R : Set ℕ} (hb : Bohr R) (hm : T.Minimal)
    (ht : RankLE 1 T) : T.Recurrent R := by
  rw [RankLE] at ht
  obtain ⟨Y,_,_,_,S,π,⟨_,_,_,d,h⟩,hz⟩ := ht
  rw [RankLE] at hz
  have he (x y) : π x = π y := Subsingleton.elim _ _
  have hc : Continuous (Function.uncurry d) := by
    apply continuousOn_univ.mp
    have ha : {p : X × X | π p.1 = π p.2} = univ := Set.eq_univ_of_forall (fun p => he _ _)
    rw [← ha]
    exact h.cont
  intro U ho hn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨ε,hε,hr⟩ := small_distance hc (fun y z => h.pos y z (he _ _)) x ho hx
  have hc' : Continuous (d x) := hc.comp (continuous_const.prodMk continuous_id)
  have ha := along_open T hm (V := {y | d x y < ε/4}) (isOpen_lt hc' continuous_const)
    ⟨x,by change d x x < _; rw [h.self]; positivity⟩ x
  obtain ⟨B,hB⟩ := second_difference (positive_syndetic ha)
  obtain ⟨n,hn,hp,hf⟩ := hb B.d B.pos B.ε B.rad B.α
  obtain ⟨a,h₁,h₂⟩ := hB (show (n:ℤ) ∈ B.region by intro j; simpa using hf j)
  have ha' := diff_shrink h he x (ε/4) h₁
  have hb' := diff_shrink h he x (ε/4) h₂
  have ht : d x (T n x) < ε/4+ε/4 + (ε/4+ε/4) :=
    diff_shrink h he x (ε/4+ε/4) ⟨a,ha',hb'⟩
  exact ⟨n,hn,hp,x,hx,hr _ (by linarith)⟩

namespace Scheme
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable [TwoSided G] (C : Scheme G)

theorem step_two : RankLE 2 C.system := by
  rw [RankLE]
  refine ⟨C.P.Base,inferInstance,inferInstance,inferInstance,C.P.shift,Prod.fst,
    ⟨continuous_fst,fun b => ⟨(b,1),rfl⟩,fun i x => rfl,fun x y => dist x.2 y.2,?_⟩,
    coord_rank _⟩
  refine ⟨(continuous_fst.snd.dist continuous_snd.snd).continuousOn,fun _ => dist_self _,
    fun x y h hne => dist_pos.mpr (fun e => hne (Prod.ext h e)),fun _ _ _ => dist_comm _ _,
    fun _ _ _ _ _ => dist_triangle _ _ _,fun i x y h => ?_⟩
  change dist (C.limit i x.1*x.2) (C.limit i y.1*y.2) = _
  rw [h,TwoSided.l]

end Scheme

end Katznelson.Drive
end
