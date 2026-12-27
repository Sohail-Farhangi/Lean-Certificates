module
public import Revision.UFLimit

/-! Passing from the generator to all integer powers via the return ultrafilter semigroup. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] {T : G} {Z : Process}

theorem good_positive (he : Z.Ergodic) (h : Good T Z T) (n : ℕ) :
    Good T Z (T^(n+1)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨p,hp⟩ := has he ih
    obtain ⟨q,hq⟩ := has he h
    exact sound (plus hp hq)

theorem good_integers (he : Z.Ergodic) (h : Good T Z T) (a : ℤ) :
    Good T Z (T^a) := by
  by_contra hh
  let U := {b | Good T Z b}ᶜ
  have hu : U ∈ 𝓝 (T^a) := (closed T Z).isOpen_compl.mem_nhds hh
  have heq : T*T^(a-1) = T^a := by
    calc
      _ = T^(1:ℤ)*T^(a-1) := by rw [zpow_one]
      _ = _ := by rw [← zpow_add,show 1+(a-1) = a by omega]
  rw [← heq] at hu
  have ha : Z.Pos Set.univ := ⟨MeasurableSet.univ,by simp⟩
  obtain ⟨t,ht,_,ht',_⟩ := h _ ((continuous_mul_const _).continuousAt (x:=T) hu)
    _ Filter.univ_mem (1-a) _ ha ∅ Set.finite_empty (by simp)
  change T^t*T^(a-1) ∈ U at ht'
  let n := (t+a-2).toNat
  have he' : ((n+1:ℕ):ℤ) = t+(a-1) := by dsimp [n]; omega
  rw [← zpow_add,← he',zpow_natCast] at ht'
  exact ht' (good_positive he h n)

theorem ergodic_point (hs : Subsingleton Z.Y) : Z.Ergodic := by
  intro A B ha hb
  obtain ⟨b,hb'⟩ := nonempty_of_measure_ne_zero hb.2.ne'
  refine ⟨0,Z.pos_mono ha (ha.1.inter (Z.mp 0 |>.measurable hb.1)) ?_⟩
  exact fun y hy => ⟨hy,show Z.R 0 y ∈ B from hs.elim b (Z.R 0 y) ▸ hb'⟩

end Katznelson.Lifting
end
