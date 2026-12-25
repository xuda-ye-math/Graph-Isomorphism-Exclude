module

public import GIMachine.First.Atom.Pointwise.Columns
public import GIMachine.First.Lift.Action
public import GIReduce.Table.Question

@[expose] public section

/-!
# The ambient generators of the joint problem

Extend each base permutation by the identity on the auxiliary domain.
Then extend the auxiliary generators by the identity on the base. The
two lists occur in the order of the generators of the direct product.
-/

namespace GI.RAM.First.Joint.Lift

open Formula GI.Tables GI.Faithful

def ambient {p n : ℕ} (l : List (Perm p)) (k : List (Perm n)) :=
  l.map (fun g => First.Lift.block p n (g,1)) ++ k.map (fun g => First.Lift.block p n (1,g))

theorem ambient_eq {G : Type} [Group G] {d p : ℕ} (R : Numbered d p G) (Z : LocalBase d) :
    ambient (R.gens.map R.action) (Z.gens.map Z.group.subtype) =
      (addAuxiliary R Z).gens.map (addAuxiliary R Z).action := by
  change _ = (productGenerators R.gens Z.gens).map
    (fun z => First.Lift.block p Z.degree (R.action z.1,Z.group.subtype z.2))
  simp only [ambient,productGenerators,List.map_append,List.map_map,Function.comp_def,
    MonoidHom.inl_apply,MonoidHom.inr_apply,map_one]

variable {α : Type} {Γ : Context α} {p n : α → ℕ}
    {l : ∀ a, List (Perm (p a))} {k : ∀ a, List (Perm (n a))}

theorem ambient_word (hp : Num Γ p) (hn : Num Γ n) (hl : Image.PermList Γ l)
    (hk : Image.PermList Γ k) :
    Image.PermList Γ (fun a => ambient (l a) (k a)) := by
  let left := fun a g => First.Lift.block (p a) (n a) (g,1)
  let right := fun a g => First.Lift.block (p a) (n a) (1,g)
  let x := fun a => (l a).length
  let y := fun a => (k a).length
  apply Image.PermList.append (xs := fun a => (l a).map (left a))
    (ys := fun a => (k a).map (right a))
  · apply Atom.Probe.mapTables (l := l) left hl.count
    exact Atom.Pointwise.join_table (hp.liftFin x) (hn.liftFin x) (hl.entries hp)
      ((Scan.Table.identity hn).liftFin x)
      (fun _ => First.Lift.left _) (fun _ => First.Lift.right _)
  · apply Atom.Probe.mapTables (l := k) right hk.count
    exact Atom.Pointwise.join_table (hp.liftFin y) (hn.liftFin y)
      ((Scan.Table.identity hp).liftFin y) (hk.entries hn)
      (fun _ => First.Lift.left _) (fun _ => First.Lift.right _)

end GI.RAM.First.Joint.Lift
