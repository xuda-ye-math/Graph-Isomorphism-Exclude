module

public import GIMachine.First.Affine.Chart.Orbit.Test
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# The position of a conjugate factor

Search the ordered representatives using the same lifted membership
test as in the orbit construction. Distinctness of the moved factors
ensures that a specified matching position is the first hit.
-/

namespace GI.RAM.First.Affine.Chart.Orbit

open Formula GI.Tables.Fixed

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (u : ∀ i, Joint.Section (d i) (s i) (G i)) (w : ∀ i, (u i).Seed)

theorem sectionIndex (hn : Num Γ s)
    (hm : Scan.Table Γ (fun i => (u i).upperBase.action (w i).g))
    (hr : Image.PermList Γ (fun i => (w i).gens.map (u i).upperBase.action))
    (hs : Image.PermList Γ (fun i => (w i).reps.map (u i).base.action))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (u i).base.action (g i)))
    (j : ∀ i, (w i).Index) (hj : ∀ i, (w i).moved ((w i).pos (j i)) = (w i).moved (g i)) :
    Num Γ (fun i => (j i).val) := by
  let n := fun i => (w i).reps.length
  have count : Num Γ n := hs.count.congr (fun _ => List.length_map _)
  have entries := Atom.Probe.entries (l := fun i => (w i).reps)
    (f := fun i => (u i).base.action) hs hn
  have same := test (Γ := Γ.bindFin n) (fun z => u z.1) (fun z => w z.1)
    (hn.liftFin n) (hm.liftFin n) (hr.liftFin n)
    (fun z => (w z.1).pos z.2) (fun z => g z.1) entries (hg.liftFin n)
  apply Image.firstFin count
    (p := fun i k => (w i).moved ((w i).pos k) = (w i).moved (g i)) same j hj
  intro i k hk he
  exact hk.ne (congrArg Fin.val ((w i).unique (he.trans (hj i).symm)))

end GI.RAM.First.Affine.Chart.Orbit
