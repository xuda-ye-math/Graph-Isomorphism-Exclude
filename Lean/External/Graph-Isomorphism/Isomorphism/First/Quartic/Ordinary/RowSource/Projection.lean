module

public import Isomorphism.First.Quartic.Ordinary.RowSource.Top
public import Isomorphism.First.Quartic.Ordinary.RowSource.Stage
public import GIMachine.Quartic.Affine.TopOnly.Columns

@[expose] public section

/-!
# Recovering the top on the source subgroup

The carrier action on the cover is faithful. A paired lift therefore
transfers the given top to any visible source list. The two lists on
the source roots are also the input to the exact kernel and preimage
procedures used by the row presentation.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}

namespace Data

variable (h : Data Γ x) (t : Layers.TopData Γ (fun i => (x i).F))

include h t

theorem topTables (l : ∀ i, List (x i).source.D)
    (hl : PermList Γ (fun i => (l i).map (x i).act)) :
    PermList Γ (fun i => (l i).map ((x i).source.Q.subtype.comp (x i).source.top)) := by
  let f := fun i => (x i).v.cover.group.subtype
  let g := fun i => (x i).F.top
  let s := fun i => (x i).v.cover.generators
  let u := fun i => (l i).map (x i).source.D.subtype
  have hw : PermList Γ (fun i => (u i).map (f i)) := by
    apply Word.congr hl
    intro i
    dsimp only [u]
    rw [List.map_map]
    rfl
  apply Word.congr (Atom.Lift.transfer f g (fun i => (x i).v.cover.group.subtype_injective)
    s u (fun i => (x i).v.cover.generated) h.degree t.degree h.given.generators t.generators hw)
  intro i
  dsimp only [u]
  rw [List.map_map]
  rfl

theorem top (g : ∀ i, (x i).source.D)
    (hg : Scan.Table Γ (fun i => (x i).act (g i))) :
    Scan.Table Γ (fun i => (x i).source.Q.subtype ((x i).source.top (g i))) := by
  have hs := h.topTables t (fun i => [g i])
    ((PermList.empty (fun i => (x i).v.degree)).cons hg)
  exact hs.data.congr fun _ => List.append_nil _

theorem topLeft :
    PermList Γ (fun i => ((x i).s.left (x i).w).generators.map
      ((x i).source.Q.subtype.comp (x i).source.top)) :=
  h.topTables t _ h.left

theorem topRight :
    PermList Γ (fun i => ((x i).s.right (x i).w).generators.map
      ((x i).source.Q.subtype.comp (x i).source.top)) :=
  h.topTables t _ h.right

theorem topRoots :
    PermList Γ (fun i => (x i).source.roots.map
      ((x i).source.Q.subtype.comp (x i).source.top)) :=
  h.topTables t _ h.roots

theorem numbered :
    PermList Γ (fun i => (x i).source.numbered.gens.map (x i).source.numbered.action) := by
  apply Word.congr (h.topRoots t)
  intro i
  change _ = (Codec.permutation _).list.put
    (((x i).source.roots.map (x i).source.top).map (x i).source.Q.subtype)
  rw [List.map_map]
  rfl

theorem kernelList :
    PermList Γ (fun i => (x i).source.kernelList.map (x i).source.cover) :=
  First.Quartic.Inflation.Affine.TopOnly.Columns.kernel
    (fun i => (x i).source.cover) (fun i => (x i).source.Q.subtype)
    (fun i => (x i).source.top) (fun i => (x i).source.roots)
    h.degree t.degree h.roots (h.topRoots t)

theorem pick (q : ∀ i, (x i).source.Q)
    (hq : Scan.Table Γ (fun i => (x i).source.Q.subtype (q i))) :
    Scan.Table Γ (fun i => (x i).source.cover ((x i).source.pick (q i))) :=
  First.Quartic.Inflation.Affine.TopOnly.Columns.pick
    (fun i => (x i).source.cover) (fun i => (x i).source.Q.subtype)
    (fun i => (x i).source.top) (fun i => (x i).source.roots)
    h.degree t.degree h.roots (h.topRoots t) q hq

end Data

end GI.Quartic.OrdinaryRAM.Regular.Rows
