module

public import GIMachine.First.Atom.Probe.Seek
public import GIMachine.First.Atom.Pointwise.Roster

@[expose] public section

/-!
# Trying the image of one point

The domain order determines the order of the successful representatives.
Failed searches contribute an empty list.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe

open Formula Image

variable {α : Type} {Γ : Context α} (v : α → View) (t : ∀ a, List (v a).G)
    (x : ∀ a, (v a).X) (s : ∀ a, List (v a).G) (u : ∀ a, (v a).G)

theorem points_length (hn : Num Γ (fun a => (v a).n)) :
    Num Γ (fun a => (v a).D.points.length) :=
  hn.congr fun a => ((v a).D.length.trans (v a).size).symm

theorem trials (hn : Num Γ (fun a => (v a).n))
    (ht : PermList Γ (fun a => (t a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hu : Scan.Table Γ (fun a => (v a).act (u a))) :
    PermList Γ (fun a => ((v a).D.trials (t a) (x a) (s a) (u a)).map (v a).act) := by
  let l := fun a => (v a).D.points
  let k := fun a => (l a).length
  let w := fun z : Σ a, Fin (k a) => v z.1
  let y := fun z : Σ a, Fin (k a) => (l z.1).get z.2
  have hy := Pointwise.get_num w (fun z => l z.1) Sigma.snd
    ((Pointwise.all_points v hn).liftFin k) (Num.finIndex Γ k)
  let r := fun a p => (v a).D.requests (x a) (t a) p
  have h := requests w (fun z => t z.1) (fun z => x z.1) y (hn.liftFin k)
    (ht.liftFin k) (hx.liftFin k) hy
  have result := seek w (fun z => s z.1) (fun z => u z.1) (fun z => r z.1 (y z))
    (hn.liftFin k) (hs.liftFin k) (hu.liftFin k) h.1 h.2
  apply Word.congr (collect (l := l) (fun a p =>
    ((v a).D.seek (r a p) (s a) (u a)).toList.map (v a).act)
    (points_length v hn) result)
  intro a
  simp only [Service.Domain.trials, List.filterMap_eq_flatMap_toList, List.map_flatMap, l, r]

end GI.RAM.First.Atom.Probe
