module
public import IET.EndpointMove
public import IET.Path

/-! # The two right moves preserve the endpoint paths -/

@[expose] public section

namespace IET.Endpoint

variable {ι F : Type*} {a b : ι} {t s u : List ι}

theorem slide_ne (hn : (s ++ a :: (u ++ [b])).Nodup) : a ≠ b := by
  intro h
  exact (List.nodup_cons.mp hn.of_append_right).1 (by simp [h])

theorem short_notMem (hn : (t ++ [a]).Nodup) : a ∉ t :=
  fun ha => hn.disjoint ha (by simp)

variable [DecidableEq ι] [Field F] {d : Data ι F} {x y : F}

/-- Top win: both new paths end at the old left endpoint of the last
bottom edge. The old terminal coincidence is recovered from the paths. -/
theorem top_paths (q : ι → Fˣ)
    (ht : Path d.L d.R x (t ++ [a]) y)
    (hs : Path d.l d.r x (s ++ a :: (u ++ [b])) y)
    (hnt : (t ++ [a]).Nodup)
    (hns : (s ++ a :: (u ++ [b])).Nodup) :
    Path (topMove q d a b).L (topMove q d a b).R x (t ++ [a]) (d.l b) ∧
    Path (topMove q d a b).l (topMove q d a b).r x (s ++ a :: b :: u) (d.l b) ∧
    d.R a = d.r b := by
  let D := topMove q d a b
  have hab := slide_ne hns
  obtain ⟨h₁, ha⟩ := path_shorten (p' := D.L) (r' := D.R) (z := d.l b) ht
    (short_notMem hnt) (fun _ => rfl) (fun i hi => by simp [D, topMove, hi])
    (by simp [D, topMove])
  obtain ⟨h₂, hb⟩ := path_slide (p' := D.l) (r' := D.r) hs hns
    (fun i hi => by simp [D, topMove, hi]) (fun i hi hj => by simp [D, topMove, hi, hj])
    (by simp [D, topMove, hab]) (by simp [D, topMove])
  exact ⟨h₁, h₂, ha.trans hb.symm⟩

/-- Bottom win: the common final endpoint is the old left endpoint of
the last top edge. -/
theorem bottom_paths (q : ι → Fˣ)
    (ht : Path d.L d.R x (t ++ b :: (u ++ [a])) y)
    (hs : Path d.l d.r x (s ++ [b]) y)
    (hnt : (t ++ b :: (u ++ [a])).Nodup)
    (hns : (s ++ [b]).Nodup) :
    Path (bottomMove q d a b).L (bottomMove q d a b).R x (t ++ b :: a :: u) (d.L a) ∧
    Path (bottomMove q d a b).l (bottomMove q d a b).r x (s ++ [b]) (d.L a) ∧
    d.R a = d.r b := by
  let D := bottomMove q d a b
  have hba := slide_ne hnt
  obtain ⟨h₁, ha⟩ := path_slide (p' := D.L) (r' := D.R) ht hnt
    (fun i hi => by simp [D, bottomMove, hi]) (fun i hi hj => by simp [D, bottomMove, hi, hj])
    (by simp [D, bottomMove, hba]) (by simp [D, bottomMove])
  obtain ⟨h₂, hb⟩ := path_shorten (p' := D.l) (r' := D.r) (z := d.L a) hs
    (short_notMem hns) (fun _ => rfl) (fun i hi => by simp [D, bottomMove, hi])
    (by simp [D, bottomMove])
  exact ⟨h₁, h₂, ha.trans hb.symm⟩

/-- Bundled top-win statement in the original, forward time convention. -/
theorem top_step {q : ι → Fˣ} (hd : Fits q d)
    (ht : Path d.L d.R x (t ++ [a]) y)
    (hs : Path d.l d.r x (s ++ a :: (u ++ [b])) y)
    (hnt : (t ++ [a]).Nodup)
    (hns : (s ++ a :: (u ++ [b])).Nodup) :
    let D := topMove q d a b
    Path D.L D.R x (t ++ [a]) (d.l b) ∧ Path D.l D.r x (s ++ a :: b :: u) (d.l b) ∧
    Fits (gain q a b b) D ∧ cochain (gain q a b b) D = prefixAct q a b b (cochain q d) := by
  obtain ⟨h₁, h₂, he⟩ := top_paths q ht hs hnt hns
  exact ⟨h₁, h₂, top_fits (slide_ne hns) he hd, top_cochain he hd⟩

/-- Bundled bottom-win statement in the original, forward time convention. -/
theorem bottom_step {q : ι → Fˣ} (hd : Fits q d)
    (ht : Path d.L d.R x (t ++ b :: (u ++ [a])) y)
    (hs : Path d.l d.r x (s ++ [b]) y)
    (hnt : (t ++ b :: (u ++ [a])).Nodup)
    (hns : (s ++ [b]).Nodup) :
    let D := bottomMove q d a b
    Path D.L D.R x (t ++ b :: a :: u) (d.L a) ∧ Path D.l D.r x (s ++ [b]) (d.L a) ∧
    Fits (gain q a b a) D ∧ cochain (gain q a b a) D = prefixAct q a b a (cochain q d) := by
  obtain ⟨h₁, h₂, he⟩ := bottom_paths q ht hs hnt hns
  exact ⟨h₁, h₂, bottom_fits (slide_ne hnt).symm he hd, bottom_cochain he hd⟩

end IET.Endpoint
