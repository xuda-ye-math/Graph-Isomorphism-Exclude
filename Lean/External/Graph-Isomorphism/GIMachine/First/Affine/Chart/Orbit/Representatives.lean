module

public import GIMachine.First.Affine.Chart.Orbit.Test
public import GIMachine.First.Affine.Chart.Seed.Stages

@[expose] public section

/-!
# Ordered representatives for all conjugates of the seed factor

The search points are classes of ambient elements modulo equality of
the factors they reach. Use the lifted comparison to prune the search
and the degree-squared bound on the final list to bound the iteration.
The returned permutation tables follow the section's exact order.
-/

namespace GI.RAM.First.Affine.Chart.Orbit

open Formula GI.Tables.Fixed

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (u : ∀ i, Joint.Section (d i) (s i) (G i)) (w : ∀ i, (u i).Seed)

theorem sectionReps (hn : Num Γ s)
    (hm : Scan.Table Γ (fun i => (u i).upperBase.action (w i).g))
    (hr : Image.PermList Γ (fun i => (w i).gens.map (u i).upperBase.action))
    (ha : Image.PermList Γ (fun i => (u i).base.gens.map (u i).base.action)) :
    Image.PermList Γ (fun i => (w i).reps.map (u i).base.action) := by
  let X := fun i => OrbitTest.Point (u i).shifts (w i).T
  let : ∀ i, DecidableEq (X i) := fun i =>
    OrbitTest.equality (u i).shifts (w i).T (w i).test
  have cap : Num Γ (fun i => (s i) ^ 2) := (hn.mul hn).congr (fun _ => (pow_two _).symm)
  refine Seed.stages (X := X) (fun i => OrbitTest.action (u i).shifts (w i).T)
    (fun i => OrbitTest.start (u i).shifts (w i).T) (fun i => (u i).base.action)
    (fun i => (u i).base.gens) hn cap ha (fun i => (w i).covers.1) ?_
  intro β Δ e r he g h hg hh
  apply (test (Γ := Δ) (fun i => u (e i)) (fun i => w (e i))
    (hn.pull e r he) (Word.pull hm e r he) (Word.pull hr e r he) g h hg hh).congr
  intro i
  exact congrArg Image.bit (propext (point_iff (u (e i)) (w (e i)) (g i) (h i)).symm)

end GI.RAM.First.Affine.Chart.Orbit
