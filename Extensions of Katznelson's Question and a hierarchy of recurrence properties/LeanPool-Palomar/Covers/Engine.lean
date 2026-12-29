module
public import Covers.Ray

/-! A generator can be taken arbitrarily close to the identity, with all finite changes in its uniform power closure. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Loom
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

variable (S : Loom)

scoped instance rowMeas : MeasurableSpace S.Space := borel _
scoped instance rowBorel : BorelSpace S.Space := ⟨rfl⟩

theorem ray_mem (n : ℕ) (a : Deck) : S.ray n a ∈ S.moves :=
  ⟨n,_,outside n a,rfl⟩

theorem one_mem : (1 : Motion S.Space) ∈ S.moves := by
  have h : FiniteAt 0 0 := fun _ _ => rfl
  exact ⟨0,0,h,(S.turn_zero h).symm⟩

structure Engine where
  T : Motion S.Space
  approx : T ∈ closure S.moves
  dense : S.moves ⊆ closure (Set.range fun n : ℕ => T ^ n)

theorem engine {U : Set (Motion S.Space)} (hU : U ∈ 𝓝 1) :
    ∃ E : S.Engine, E.T ∈ U := by
  let _ := metrizableSpaceMetric S.Space
  obtain ⟨g,⟨hg,hd⟩,he⟩ := generate S.possible S.one_mem hU
  exact ⟨⟨g,hd,he⟩,hg⟩

theorem commute {f g : Motion S.Space} (hf : f ∈ S.moves) (hg : g ∈ S.moves) :
    Commute f g := by
  obtain ⟨n,a,ha,rfl⟩ := hf
  obtain ⟨m,b,hb,rfl⟩ := hg
  have he : FiniteAt (n+m) (a+b) := fun j hj => by
    rw [Pi.add_apply,ha j (by omega),hb j (by omega),zero_add]
  have he' : FiniteAt (n+m) (b+a) := add_comm a b ▸ he
  exact ((S.turn_add ha hb he).symm.trans
    (S.same he he' (add_comm a b))).trans (S.turn_add hb ha he')

theorem Engine.comm {S : Loom} (E : S.Engine) {f : Motion S.Space} (hf : f ∈ S.moves) :
    Commute f E.T :=
  closure_minimal (s:=S.moves) (t:={g | f*g = g*f}) (fun _ hg => S.commute hf hg)
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) E.approx

end Katznelson.Eleven.Loom
end
