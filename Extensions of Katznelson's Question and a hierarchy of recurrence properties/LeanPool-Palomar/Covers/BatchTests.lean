module
public import Covers.FiniteTest

/-! All strict output tests persist on one open neighbourhood of the generator. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

open Gears.UnitAt

abbrev report (g : Motion D.X) (x : D.X) (n : ℤ) := sense ((g ^ n).home x)

structure Checks (F : Finset (Jump D.P D.A)) (k : ℕ) (g : Motion D.X) : Prop where
  pair : ∀ a d : ↥F, a.val.Next d.val → ∀ x, Turned B.C.ε (sense x)
    (report g x (B.labels.num a - B.labels.num d))
  single : ∀ a : ↥F, a.val.bit = false → ∀ x,
    dist (report g x (B.labels.num a)).1 (quarter*(sense x).1) < B.C.ε ∨
    dist (report g x (B.labels.num a)).2 (sense x).2 < B.C.ε
  identity : ∀ x, dist (sense x) (report g x 1) < B.C.ε
  lag : ∀ i : Fin k, ∀ x, dist (report g x (B.labels.L i.val))
    (sense ((D.L.ray (i.val+1) (lone i.val)).home x)) < tol (B.C.ε/32) i.val

theorem native_checks (F : Finset (Jump D.P D.A)) (k : ℕ) : B.Checks F k B.T := by
  constructor
  · intro a d ha x
    simpa only [zero_add,reading,zpow_zero,id_home] using (B.lemma25_2 x 0).1 a d ha
  · intro a ha x
    simpa only [zero_add,reading,zpow_zero,id_home] using (B.lemma25_2 x 0).2.1 a ha
  · intro x
    simpa only [zero_add,reading,zpow_zero,id_home] using (B.lemma25_2 x 0).2.2.1
  · intro i x
    simpa only [zero_add,reading,zpow_zero,id_home,System.zero] using
      (B.lemma25_2 x 0).2.2.2 i.val

theorem tested_near (F : Finset (Jump D.P D.A)) (k : ℕ) :
    ∀ᶠ g in 𝓝 B.T, B.Checks F k g := by
  have h := B.native_checks F k
  have cs : Continuous (fun z : D.X × Pair => sense z.1) := sense_cont.comp continuous_fst
  have cc : Continuous (fun z : D.X × Pair => z.2) := continuous_snd
  have a : ∀ᶠ g in 𝓝 B.T, ∀ a d : ↥F, a.val.Next d.val → ∀ x, Turned B.C.ε (sense x)
      (report g x (B.labels.num a - B.labels.num d)) := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro d
    by_cases hs : a.val.Next d.val
    · have e := B.finite_test (B.labels.num a - B.labels.num d)
        (p:=fun x y => Turned B.C.ε (sense x) y) (by
          exact (isOpen_lt (cc.fst.dist (continuous_const.mul cs.fst)) continuous_const).union
            (isOpen_lt (cc.snd.dist (continuous_const.mul cs.snd)) continuous_const)) (h.pair a d hs)
      exact e.mono fun _ he _ => he
    exact Eventually.of_forall fun _ h' => (hs h').elim
  have b : ∀ᶠ g in 𝓝 B.T, ∀ a : ↥F, a.val.bit = false → ∀ x,
      dist (report g x (B.labels.num a)).1 (quarter*(sense x).1) < B.C.ε ∨
      dist (report g x (B.labels.num a)).2 (sense x).2 < B.C.ε := by
    apply eventually_all.mpr
    intro a
    by_cases hs : a.val.bit = false
    · have e := B.finite_test (B.labels.num a)
        (p:=fun x y => dist y.1 (quarter*(sense x).1) < B.C.ε ∨ dist y.2 (sense x).2 < B.C.ε)
        (by
          exact (isOpen_lt (cc.fst.dist (continuous_const.mul cs.fst)) continuous_const).union
            (isOpen_lt (cc.snd.dist cs.snd) continuous_const)) (h.single a hs)
      exact e.mono fun _ he _ => he
    exact Eventually.of_forall fun _ h' => (hs h').elim
  have c := B.finite_test 1 (p:=fun x y => dist (sense x) y < B.C.ε)
    (isOpen_lt (cs.dist cc) continuous_const) h.identity
  have d : ∀ᶠ g in 𝓝 B.T, ∀ i : Fin k, ∀ x, dist (report g x (B.labels.L i.val))
      (sense ((D.L.ray (i.val+1) (lone i.val)).home x)) < tol (B.C.ε/32) i.val := by
    apply eventually_all.mpr
    intro i
    exact B.finite_test (B.labels.L i.val)
      (p:=fun x y => dist y (sense ((D.L.ray (i.val+1) (lone i.val)).home x)) <
        tol (B.C.ε/32) i.val)
      (isOpen_lt (cc.dist (sense_cont.comp
        ((D.L.ray _ _).home.continuous.comp continuous_fst))) continuous_const) (h.lag i)
  filter_upwards [a,b,c,d] with g ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

end Katznelson.Eleven.Tempo
end
