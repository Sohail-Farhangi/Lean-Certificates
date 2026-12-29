module
public import Covers.Rise

/-! If the selected guard does not fill up, every contributing copy is protected. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Palette Probes Spin FiniteRotation Switches Iris
open scoped Real Quaternion

open Routing
namespace UnitAt
variable {r : Specs} {t : ℕ} (A : UnitAt r t)

variable {A} {x y : Torus} {c : Plug t} {m : Order}

theorem Rise.shield (h : A.Rise c x y) (he : (fuse m (A.wire x c)).tail ≠ 0)
    {b : Bool} (hd : dimmer (A.wt x b) ≠ 0) :
    A.C.P (A.point y b).1 (A.point y b).2 = A.C.P (A.point x b).1 (A.point x b).2 ∧
    light (A.face (A.point y b)) = false ∧ light (A.face (A.point x b)) = false := by
  obtain ⟨_,hu,hv⟩ := h b
  have ha : (Switches.port (A.face (A.point x b) c.1) c.2).1 ≠ full :=
    fun e => he (fuse_full _ _ b (bright_on hd e))
  obtain ⟨j,hj,hh,_⟩ := hv.action.guard ha
  unfold face at hv ⊢
  rw [hu] at hv ⊢
  exact A.C.protected_step hv ⟨j,hj,hh.le⟩

theorem Rise.hold (h : A.Rise c x y) (he : (fuse m (A.wire x c)).tail ≠ 0) :
    A.hill y = A.hill x := by
  funext b
  rw [hill,hill,hi,hi,(h b).1]
  by_cases hd : dimmer (A.wt x b) = 0
  · rw [hd,zero_smul,zero_smul]
  obtain ⟨h1,h2,h3⟩ := h.shield he hd
  rw [h1,glow_on h2,glow_on h3]

theorem Rise.solid (h : A.Rise c x y) (he : (fuse m (A.wire x c)).tail ≠ 0) (u : Order) :
    (fuse u (A.hill x)).tail = 0 := by
  obtain ⟨b,hb⟩ := (Hub.peak (Hub.N A.H) x).2
  have hd : dimmer (A.wt x b) ≠ 0 := by
    change A.wt x b = 1 at hb
    rw [hb,dimmer,Switches.clip_one (by norm_num)]; exact one_ne_zero
  exact fuse_full _ _ b (A.hill_on hb (h.shield he hd).2.2)

end UnitAt

end Katznelson.Gears
end
