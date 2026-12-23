module
public import Witness.Degree

@[expose] public section
namespace Witness
open Finset

variable {A : Type} [CommRing A] {s : Block} {d e : ℕ} {p q : MapB A}

theorem Deg.mul (hp : Deg s d p) (hq : Deg s e q) : Deg s (d+e) (p * q) := by
  induction d generalizing s p q e with
  | zero =>
    rw [zero_add]
    refine (hq.map (AddMonoidHom.mulLeft (p ∅))).congr ?_
    intro E hE
    change p ∅ * q E = p E * q E
    rw [hp E hE]
  | succ d ih =>
    induction e generalizing s p q with
    | zero =>
      rw [add_zero]
      refine (hp.map (AddMonoidHom.mulRight (q ∅))).congr ?_
      intro E hE
      change p E * q ∅ = p E * q E
      rw [hq E hE]
    | succ e je =>
      intro D hD
      have u := ih (hp D hD) (hq.translate hD)
      have v := je (hp.tail subset_union_left) (hq D hD)
      rw [Nat.add_succ, ← Nat.succ_add] at u
      refine (u.add v).congr ?_
      intro E _
      simp only [jump, Pi.add_apply, Pi.mul_apply]
      ring

theorem Deg.sum {G : Type} [AddCommGroup G] (a : ℕ → G) :
    Deg ∅ 1 (fun E => ∑ i ∈ E, a i) := by
  intro D _ E he
  have hd : Disjoint D E := (disjoint_union_right.mp he).2.symm
  simp [jump, sum_union hd]

structure Blocks where
  run : Block → Block
  empty : run ∅ = ∅
  union : ∀ D E, run (D ∪ E) = run D ∪ run E
  disj : ∀ {D E}, Disjoint D E → Disjoint (run D) (run E)
  pos : ∀ {D}, D.Nonempty → (run D).Nonempty

instance : CoeFun Blocks (fun _ => Block → Block) := ⟨Blocks.run⟩

def Blocks.id : Blocks := ⟨fun E => E, rfl, fun _ _ => rfl, fun h => h, fun h => h⟩

def Blocks.comp (b c : Blocks) : Blocks where
  run E := b (c E)
  empty := by rw [c.empty, b.empty]
  union D E := by rw [c.union, b.union]
  disj h := b.disj (c.disj h)
  pos h := b.pos (c.pos h)

theorem Deg.blocks {G : Type} [AddCommGroup G] {p : MapB G} (b : Blocks)
    (h : Deg (b s) d p) : Deg s d (fun E => p (b E)) := by
  induction d generalizing s p with
  | zero =>
    intro E he
    simpa only [b.empty] using (h (b E) (b.disj he))
  | succ d ih =>
    intro D hD
    have r := h (b D) (b.disj hD)
    rw [← b.union] at r
    refine (ih r).congr ?_
    intro E _
    simp only [jump,b.union]

theorem Deg.restrict {G : Type} [AddCommGroup G] {p : MapB G} (h : Deg ∅ d p)
    (b : Blocks) : Deg ∅ d (fun E => p (b E)) :=
  Deg.blocks b (by rw [b.empty]; exact h)

end Witness
