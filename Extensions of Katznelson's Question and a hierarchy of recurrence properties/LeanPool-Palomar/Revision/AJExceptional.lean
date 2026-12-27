module
public import Revision.AJReduce

/-! A marked nonlinear coordinate stays separate from the whole shifted copy outside finitely many shifts. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining
variable {Z : Process}

theorem flip_degree (p q : Poly) : (p-q).natDegree = (q-p).natDegree := by
  rw [← natDegree_neg,neg_sub]

theorem avoids {p : Poly} (hp : 1 < p.natDegree) (q : Poly) :
    ∀ᶠ h : ℤ in atTop, (p - taylor h q).natDegree ≠ 0 := by
  have ht : {i : ℤ | (taylor i p - q).natDegree = 0}.Finite := (collisions hp).finite
  obtain ⟨c,hc⟩ := ht.bddBelow
  filter_upwards [eventually_gt_atTop (-c)] with i hi
  intro he
  have hm : (taylor (-i) p - q).natDegree = 0 := by
    have hh := natDegree_taylor (p - taylor i q) (-i)
    rw [map_sub,taylor_taylor] at hh
    simpa using hh.trans he
  have hb : c ≤ -i := hc hm
  omega

theorem avoids_list {p : Poly} (hp : 1 < p.natDegree) (w : Word Z) :
    ∀ᶠ h : ℤ in atTop, Apart p (Word.move 0 h w).conjW := by
  classical
  filter_upwards [eventually_all_finset w.toFinset |>.mpr (fun l _ => avoids hp l.1)] with h hh
  intro l hl
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  simpa using hh j (List.mem_toFinset.mpr hj)

def Invisible (a : Signal Z) :=
  ∀ p : Poly, 1 < p.natDegree → ∀ w : Word Z, Apart p w →
    Tendsto (fun m => (Weight.block m).avg (fun t => ∫ y, Word.raw ((p,a)::w) t y ∂Z.μ))
      atTop (𝓝 0)

namespace Law
variable (J : Law Z)
theorem disappears (h : Moments J) {p : Poly} (hp : 1 < p.natDegree)
    {a : Signal Z} (ha : Invisible a) {w : Word Z} (hw : Apart p w) :
    J.plane.CP.Gone (J.cyl ((p,a)::w)).vec := by
  filter_upwards [avoids_list hp ((p,a)::w)] with i hi
  have ht := ha p hp (w ++ (Word.move 0 i ((p,a)::w)).conjW) (by
    intro l hl; exact (List.mem_append.mp hl).elim (hw l) (hi l))
  have hh := tendsto_nhds_unique (h _) ht
  change ⟪J.U (b i) (J.cyl ((p,a)::w)).vec,(J.cyl ((p,a)::w)).vec⟫ = 0
  rw [← J.moved,real_complex (A:=J.seq),J.product, List.cons_append,hh,map_zero]
end Law
end Joining

end Katznelson.Lifting.Averaging
end
