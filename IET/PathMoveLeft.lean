module
public import IET.PathMove

/-! # The two left moves by reflection

Both exchange orders are reversed, and both endpoint pairs are swapped.
The cycle acquires a minus sign, while the cochain is unchanged. Returning
to the original coordinates reverses space a second time, never time.
-/

@[expose] public section
noncomputable section

namespace IET.Endpoint

variable {ι F : Type*} {a b : ι} {t s u : List ι}

def Data.reflect (d : Data ι F) : Data ι F := ⟨d.R, d.L, d.r, d.l⟩

@[simp] theorem reflect_reflect (d : Data ι F) : d.reflect.reflect = d := rfl

variable [Field F] {q : ι → Fˣ} {d : Data ι F} {x y : F}

theorem reflect_fits (hd : Fits q d) : Fits q d.reflect := by
  intro i
  change d.L i - d.R i = (q i : F) * (d.l i - d.r i)
  rw [← neg_sub (d.R i), hd i, ← neg_sub (d.r i), mul_neg]

theorem reflect_cochain (hd : Fits q d) : cochain q d.reflect = cochain q d :=
  funext fun i => (right_cochain hd i).symm

theorem reflect_cycle (d : Data ι F) : cycle d.reflect = -cycle d :=
  funext fun i => (neg_sub (d.R i) (d.L i)).symm

variable [DecidableEq ι]

def topLeftMove (q : ι → Fˣ) (d : Data ι F) (a b : ι) :=
  (topMove q d.reflect a b).reflect

def bottomLeftMove (q : ι → Fˣ) (d : Data ι F) (a b : ι) :=
  (bottomMove q d.reflect a b).reflect

theorem top_left_fits (hab : a ≠ b) (he : d.L a = d.l b) (hd : Fits q d) :
    Fits (gain q a b b) (topLeftMove q d a b) :=
  reflect_fits (top_fits hab he (reflect_fits hd))

theorem bottom_left_fits (hab : a ≠ b) (he : d.L a = d.l b) (hd : Fits q d) :
    Fits (gain q a b a) (bottomLeftMove q d a b) :=
  reflect_fits (bottom_fits hab he (reflect_fits hd))

theorem top_left_cochain (hab : a ≠ b) (he : d.L a = d.l b) (hd : Fits q d) :
    cochain (gain q a b b) (topLeftMove q d a b) = prefixAct q a b b (cochain q d) := by
  have he' : d.reflect.R a = d.reflect.r b := he
  rw [topLeftMove, reflect_cochain (top_fits hab he' (reflect_fits hd)),
    top_cochain he' (reflect_fits hd), reflect_cochain hd]

theorem bottom_left_cochain (hab : a ≠ b) (he : d.L a = d.l b) (hd : Fits q d) :
    cochain (gain q a b a) (bottomLeftMove q d a b) = prefixAct q a b a (cochain q d) := by
  have he' : d.reflect.R a = d.reflect.r b := he
  rw [bottomLeftMove, reflect_cochain (bottom_fits hab he' (reflect_fits hd)),
    bottom_cochain he' (reflect_fits hd), reflect_cochain hd]

/-- A top win at the left places b immediately before a in the bottom order. -/
theorem top_left_paths (q : ι → Fˣ)
    (ht : Path d.L d.R x (a :: t) y)
    (hs : Path d.l d.r x (b :: (u ++ a :: s)) y)
    (hnt : (a :: t).Nodup)
    (hns : (b :: (u ++ a :: s)).Nodup) :
    Path (topLeftMove q d a b).L (topLeftMove q d a b).R (d.r b) (a :: t) y ∧
    Path (topLeftMove q d a b).l (topLeftMove q d a b).r (d.r b) (u ++ b :: a :: s) y ∧
    d.L a = d.l b := by
  have ht' : Path d.reflect.L d.reflect.R y (t.reverse ++ [a]) x := by
    simpa [Data.reflect] using path_reverse ht
  have hs' : Path d.reflect.l d.reflect.r y (s.reverse ++ a :: (u.reverse ++ [b])) x := by
    simpa [Data.reflect, List.append_assoc] using path_reverse hs
  have hnt' : (t.reverse ++ [a]).Nodup := by simpa [List.append_assoc, -List.nodup_reverse] using List.nodup_reverse.mpr hnt
  have hns' : (s.reverse ++ a :: (u.reverse ++ [b])).Nodup := by
    simpa [List.append_assoc, -List.nodup_reverse] using List.nodup_reverse.mpr hns
  obtain ⟨ht'', hs'', he⟩ := top_paths (d := d.reflect) q ht' hs' hnt' hns'
  refine ⟨?_, ?_, he⟩
  · simpa [topLeftMove, Data.reflect] using path_reverse ht''
  · simpa [topLeftMove, Data.reflect, List.append_assoc] using path_reverse hs''

/-- A bottom win at the left places a immediately before b in the top order. -/
theorem bottom_left_paths (q : ι → Fˣ)
    (ht : Path d.L d.R x (a :: (u ++ b :: t)) y)
    (hs : Path d.l d.r x (b :: s) y)
    (hnt : (a :: (u ++ b :: t)).Nodup)
    (hns : (b :: s).Nodup) :
    Path (bottomLeftMove q d a b).L (bottomLeftMove q d a b).R (d.R a) (u ++ a :: b :: t) y ∧
    Path (bottomLeftMove q d a b).l (bottomLeftMove q d a b).r (d.R a) (b :: s) y ∧
    d.L a = d.l b := by
  have ht' : Path d.reflect.L d.reflect.R y (t.reverse ++ b :: (u.reverse ++ [a])) x := by
    simpa [Data.reflect, List.append_assoc] using path_reverse ht
  have hs' : Path d.reflect.l d.reflect.r y (s.reverse ++ [b]) x := by
    simpa [Data.reflect] using path_reverse hs
  have hnt' : (t.reverse ++ b :: (u.reverse ++ [a])).Nodup := by
    simpa [List.append_assoc, -List.nodup_reverse] using List.nodup_reverse.mpr hnt
  have hns' : (s.reverse ++ [b]).Nodup := by simpa [List.append_assoc, -List.nodup_reverse] using List.nodup_reverse.mpr hns
  obtain ⟨ht'', hs'', he⟩ := bottom_paths (d := d.reflect) q ht' hs' hnt' hns'
  refine ⟨?_, ?_, he⟩
  · simpa [bottomLeftMove, Data.reflect, List.append_assoc] using path_reverse ht''
  · simpa [bottomLeftMove, Data.reflect] using path_reverse hs''

/-- Bundled left top win, with the same chronological word as on the right. -/
theorem top_left_step (hd : Fits q d)
    (ht : Path d.L d.R x (a :: t) y)
    (hs : Path d.l d.r x (b :: (u ++ a :: s)) y)
    (hnt : (a :: t).Nodup)
    (hns : (b :: (u ++ a :: s)).Nodup) :
    let D := topLeftMove q d a b
    Path D.L D.R (d.r b) (a :: t) y ∧ Path D.l D.r (d.r b) (u ++ b :: a :: s) y ∧
    Fits (gain q a b b) D ∧ cochain (gain q a b b) D = prefixAct q a b b (cochain q d) := by
  obtain ⟨h₁, h₂, he⟩ := top_left_paths q ht hs hnt hns
  have hab : a ≠ b := fun h => (List.nodup_cons.mp hns).1 (by simp [← h])
  exact ⟨h₁, h₂, top_left_fits hab he hd, top_left_cochain hab he hd⟩

/-- Bundled left bottom win, again with the original time direction. -/
theorem bottom_left_step (hd : Fits q d)
    (ht : Path d.L d.R x (a :: (u ++ b :: t)) y)
    (hs : Path d.l d.r x (b :: s) y)
    (hnt : (a :: (u ++ b :: t)).Nodup)
    (hns : (b :: s).Nodup) :
    let D := bottomLeftMove q d a b
    Path D.L D.R (d.R a) (u ++ a :: b :: t) y ∧ Path D.l D.r (d.R a) (b :: s) y ∧
    Fits (gain q a b a) D ∧ cochain (gain q a b a) D = prefixAct q a b a (cochain q d) := by
  obtain ⟨h₁, h₂, he⟩ := bottom_left_paths q ht hs hnt hns
  have hab : a ≠ b := fun h => (List.nodup_cons.mp hnt).1 (by simp [h])
  exact ⟨h₁, h₂, bottom_left_fits hab he hd, bottom_left_cochain hab he hd⟩

end IET.Endpoint
end
