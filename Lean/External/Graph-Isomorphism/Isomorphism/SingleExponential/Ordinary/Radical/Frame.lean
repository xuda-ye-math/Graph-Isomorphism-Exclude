module

public import GIReduce.Vector.Homogeneous.SingleExponential.Atoms.Marker
public import GIMachine.First.Image.Normal
public import GIMachine.Quartic.Affine.Height.Enumerate.Presentation

@[expose] public section

/-!
# The two successive normal closures on visible permutation lists

Each restriction keeps the permutation degree, its numbering, and
the order of the given kernel list. The quotient and its elements
are used to specify the result, never as RAM inputs.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.Orbit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Service GI.Vector.Homogeneous.Split
open GI.RAM.First.Quartic.Inflation.Affine.Height

structure Frame where
  v : Atom.View
  Q : Type
  [group : Group Q]
  π : v.G →* Q
  onto : Function.Surjective π
  s : List v.G
  full : listGroup s = ⊤
  t : List v.G
  ker : listGroup t = π.ker
  a : v.G

attribute [instance] Frame.group

namespace Frame

variable (u : Frame)

abbrev input : Atoms.Slice u.v.G u.Q u.v.X :=
  ⟨u.v.D,u.π,u.onto,u.s,u.full,u.t,u.ker,u.a⟩

abbrev child : Frame where
  v := u.v.restrict u.input.source
  Q := Atoms.hull u.input.value
  π := u.input.descend.π
  onto := u.input.descend.onto
  s := u.input.descend.s
  full := u.input.descend.full
  t := u.input.descend.t
  ker := u.input.descend.ker
  a := u.input.descend.a

theorem child_lower : u.child.t.map u.child.v.act = u.t.map u.v.act := by
  change (liftList u.input.source u.t u.input.lower).map
    (u.v.act ∘ u.input.source.subtype) = _
  rw [← List.map_map,liftList_map]

theorem child_roots : u.child.s.map u.child.v.act =
    Image.normal (u.s.map u.v.act) [u.v.act u.a] ++ u.t.map u.v.act := by
  change (liftList u.input.source u.input.roots u.input.roots_eq.le).map
    (u.v.act ∘ u.input.source.subtype) = _
  rw [← List.map_map,liftList_map,Atoms.Slice.roots,List.map_append]
  have he := normal_map u.v.D.ρ u.v.D.faithful u.v.D.points u.v.D.covers
    u.v.act u.v.faithful u.v.size u.s [u.a]
  exact congrArg (· ++ u.t.map u.v.act) he

end Frame

variable {α β : Type} {Γ : Context α} {u : α → Frame}

structure Visible (Γ : Context α) (u : α → Frame) : Prop where
  degree : Num Γ (fun i => (u i).v.n)
  roots : PermList Γ (fun i => (u i).s.map (u i).v.act)
  lower : PermList Γ (fun i => (u i).t.map (u i).v.act)
  seed : Scan.Table Γ (fun i => (u i).v.act (u i).a)

namespace Visible

variable (h : Visible Γ u)

include h

theorem reindex (f : β → α) : Visible (Γ.reindex f) (fun i => u (f i)) :=
  ⟨h.degree.reindex f,h.roots.reindex f,h.lower.reindex f,Word.reindex h.seed f⟩

theorem child : Visible Γ (fun i => (u i).child) := by
  have ha := (PermList.empty (Γ := Γ) (fun i => (u i).v.n)).cons h.seed
  have h₁ := (h.roots.normal ha h.degree).append h.lower
  exact ⟨h.degree,Word.congr h₁ (fun i =>
    congrArg (Codec.permutation _).list.put (u i).child_roots.symm),
    Word.congr h.lower (fun i =>
    congrArg (Codec.permutation _).list.put (u i).child_lower.symm),h.seed⟩

end Visible

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.Orbit

