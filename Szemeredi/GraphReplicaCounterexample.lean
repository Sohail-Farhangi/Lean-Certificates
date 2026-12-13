module
public import Szemeredi.Coin
public import Szemeredi.GraphTests

@[expose] public section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology Classical

namespace Szemeredi.Graph

/-! # The example before the backward recovery lemma

Time n represents deletion of n+1 bits. The second singleton is constant
and omitted. Coordinates in a two-cell grid are the common base and
the bits of the first singleton at two distinct indices. -/

namespace LostReplicas
open Coin ProbabilityTheory

abbrev Base := ℕ → Bool
abbrev OneCell := Base × Bool
abbrev TwoCells := Base × Bool × Bool
abbrev baseLaw := (law : Measure Base)
abbrev cellLaw := baseLaw.prod bit
abbrev twoLaw := baseLaw.prod (bit.prod bit)

def cut (n : ℕ) (u : Base) : Base := fun i => u (i + n + 1)
def draw (n : ℕ) (u : Base) : OneCell := (cut n u,u n)
def single (n : ℕ) (z : OneCell) := draw n z.1
def both (n : ℕ) (z : TwoCells) : TwoCells := (cut n z.1,z.1 n,z.1 n)

theorem cut_mp (n : ℕ) : MeasurePreserving (cut n) baseLaw baseLaw :=
  ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => bit)
      (f := fun i : ℕ => i+n+1) (by intro a b h; dsimp only at h; omega)⟩

theorem draw_mp (n : ℕ) : MeasurePreserving (draw n) baseLaw cellLaw := by
  have hi : iIndepFun (fun (i : ℕ) (u : Base) => u i) baseLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => bit) (X := fun _ b => b) (fun _ => measurable_id)
  have hd : Disjoint (Ioi n) {n} := by simp
  have ht := hi.indepFun_set _ _ hd (fun i => measurable_pi_apply i)
  let F (x : Ioi n → Bool) (i : ℕ) := x ⟨i+n+1,by rw [mem_Ioi]; omega⟩
  let G (x : ({n} : Set ℕ) → Bool) := x ⟨n,rfl⟩
  have hf : Measurable F := Measurable.of_eval fun i => measurable_pi_apply _
  have hg : Measurable G := measurable_pi_apply _
  have hind : IndepFun (cut n) (fun u : Base => u n) baseLaw := ht.comp hf hg
  have hm := (cut_mp n).measurable
  have hn : MeasurePreserving (fun u : Base => u n) baseLaw bit :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => bit) n
  refine ⟨hm.prodMk hn.measurable,?_⟩
  unfold draw cellLaw
  rw [hind.map_prod_eq_prod_map_map hm.aemeasurable hn.measurable.aemeasurable,
    (cut_mp n).map_eq,hn.map_eq]

theorem single_mp (n : ℕ) : MeasurePreserving (single n) cellLaw cellLaw :=
  (draw_mp n).comp measurePreserving_fst

theorem shared (n : ℕ) (z : OneCell) : (single n z).1 = cut n z.1 := rfl

theorem composition (n m : ℕ) :
    cut (n+m+1) = cut n ∘ cut m ∧ single (n+m+1) = single n ∘ single m ∧
      both (n+m+1) = both n ∘ both m := by
  have hh : cut (n+m+1) = cut n ∘ cut m := by
    funext u i
    exact congrArg u (by omega : i+(n+m+1)+1 = i+n+1+m+1)
  exact ⟨hh,funext fun z => Prod.ext (congrFun hh z.1) rfl,
    funext fun z => Prod.ext (congrFun hh z.1) rfl⟩

theorem collapse (n : ℕ) (z : TwoCells) :
    ((both n z).1,(both n z).2.1) = single n (z.1,z.2.1) ∧
    ((both n z).1,(both n z).2.2) = single n (z.1,z.2.2) ∧
    (both n z).2.1 = (both n z).2.2 := ⟨rfl,rfl,rfl⟩

def different : Set TwoCells := univ ×ˢ (({true} : Set Bool) ×ˢ ({false} : Set Bool))

theorem measurable_different : MeasurableSet different :=
  MeasurableSet.univ.prod ((measurableSet_singleton _).prod (measurableSet_singleton _))

theorem reference_mass : twoLaw.real different = 1/4 := by
  rw [different,twoLaw,measureReal_prod_prod,measureReal_prod_prod]
  norm_num [bit,measureReal_def,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply]

theorem collapsed_mass (n : ℕ) : twoLaw.real (both n ⁻¹' different) = 0 := by
  have he : both n ⁻¹' different = ∅ := by
    ext x
    simp [both,different]
  simp [he]

theorem not_preserved (n : ℕ) : ¬ MeasurePreserving (both n) twoLaw twoLaw := by
  intro h
  have he := h.measureReal_preimage measurable_different.nullMeasurableSet
  rw [collapsed_mass,reference_mass] at he
  norm_num at he

/-- Even along an arbitrary ultrafilter the replicated law cannot
produce the original rectangle probabilities. -/
theorem not_recovered (q : Ultrafilter ℕ) :
    ¬ Tendsto (fun n => twoLaw.real (both n ⁻¹' different)) (q : Filter ℕ)
      (𝓝 (twoLaw.real different)) := by
  simp only [collapsed_mass,reference_mass]
  intro h
  have e := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at e

end LostReplicas

end Szemeredi.Graph
