module

public import GIMachine.First.Joint.Lift.Cell
public import GIMachine.First.Atom.Lift.Result

@[expose] public section

/-!
# The generators of a full preimage in a second row action

The paired input for the projection and the paired input for the
requested action share a faithful first coordinate. Project the ordered
preimage generators to that coordinate, then recover the new second
coordinates from their own generator pairs.
-/

namespace GI.RAM.First.Joint.Lift

open Formula GI.Tables

variable {α : Type} {Γ : Context α} {s b d n : α → ℕ}
    {H P : α → Type} [∀ a, Group (H a)] [∀ a, Group (P a)]
    (D : ∀ a, Fixed.Projection (d a) (s a) (b a) (H a) (P a))
    (ρ : ∀ a, RightAction (H a) (Fin (n a))) (ys : ∀ a, List (P a))

theorem first_word (hs : Num Γ s) (hb : Num Γ b)
    (hx : Scan.Batch Γ (fun a => (D a).base.gens.map (Factor.visible (D a))))
    (hy : Image.PermList Γ (fun a => (ys a).map (D a).target)) :
    Image.PermList Γ (fun a => ((D a).generators (ys a)).map (D a).base.action) := by
  have lifted := Factor.generators_word hs hb hx hy
  let zs := fun a => Factor.generators ((D a).base.gens.map (Factor.visible (D a)))
    ((ys a).map (D a).target)
  apply Word.congr (Atom.Probe.mapTables (l := zs) (fun _ => Prod.fst)
    lifted.count (lifted.entries hs hb).left)
  intro a
  dsimp only [zs]
  rw [← Factor.generators_eq, List.map_map]
  rfl

theorem generators_word (hs : Num Γ s) (hb : Num Γ b) (hn : Num Γ n)
    (hx : Scan.Batch Γ (fun a => (D a).base.gens.map (Factor.visible (D a))))
    (hr : Scan.Batch Γ (fun a => (D a).base.gens.map ((D a).base.action.prod (ρ a).toPerm)))
    (hy : Image.PermList Γ (fun a => (ys a).map (D a).target)) :
    Scan.Batch Γ (fun a => ((D a).generators (ys a)).map
      ((D a).base.action.prod (ρ a).toPerm)) := by
  apply Atom.Lift.restore hs hn hr
  · apply Word.congr (first_word D ys hs hb hx hy)
    intro a
    dsimp only
    rw [List.map_map]
    rfl
  · intro a
    rw [listGroup_map]
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ e
    exact congrArg ((D a).base.action.prod (ρ a).toPerm) ((D a).base.injective e)
  · intro a z hz
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hz
    rw [listGroup_map,(D a).base.generated]
    exact ⟨g,Subgroup.mem_top _,rfl⟩

end GI.RAM.First.Joint.Lift
