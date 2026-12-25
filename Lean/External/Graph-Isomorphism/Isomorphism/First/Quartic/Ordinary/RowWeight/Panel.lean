module

public import Isomorphism.First.Quartic.Ordinary.RowWeight.Total
public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Pieces
public import GIReduce.Bound.Height.Supported.Weight

@[expose] public section

/-!
# Row mass and height from the numbered side

The top kernel acts on the original cover. Both the roots and the null
list therefore use permutations of the original degree. The null list
is attached to the kernel before compression so that the ordered list
agrees with the one used in the semantic height run.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.RAM.Quartic.Aligned.Common.Schedule.Iteration
open GI.Faithful GI.Faithful.Linked GI.Service

variable (p : Panel) [DecidableEq p.G]

abbrev onKernel : Atom.View where
  G := p.x.P.top.ker
  X := Fin p.m
  D := p.x.kernelDomain
  n := p.m
  e := Equiv.refl _
  order := List.map_id _

theorem kernel_act : p.onKernel.act = p.u.comp p.x.P.top.ker.subtype := by
  apply MonoidHom.ext
  intro g
  change (Equiv.refl _).permCongrHom
    ((RightAction.ofPerm (p.u.comp p.x.P.top.ker.subtype)).toPerm g) = _
  rw [RightAction.toPerm_ofPerm]
  rfl

theorem lift_root : p.x.roots.map p.onKernel.act =
    (p.x.input.lift p.x.generators).kernel.map p.u := by
  rw [p.kernel_act]
  change p.x.roots.map (p.u ∘ p.x.P.top.ker.subtype) = _
  rw [← List.map_map,p.root_list]

theorem lift_null (a : Fin p.k) : (p.x.nullList a).map p.onKernel.act =
    (p.x.input.rowGens a).map p.u := by
  rw [p.kernel_act]
  change (p.x.nullList a).map (p.u ∘ p.x.P.top.ker.subtype) = _
  rw [← List.map_map,Presented.nullList,liftList_map]

abbrev rowTask [Finite p.G] (a : Fin p.k) : Task where
  v := p.onKernel
  H := p.x.Source a
  π := p.x.P.original.coordinate a
  onto := @QuotientGroup.mk'_surjective _ _ _ (p.x.P.original.null_normal a)
  s := p.x.roots
  hs := p.x.roots_eq
  k := (p.x.nullNode a).gens
  hk := (p.x.nullNode a).generated.trans (p.x.P.original.coordinate_ker a).symm

namespace Known

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel} [∀ i, DecidableEq (p i).G]
    (h : Known Γ p)
include h

theorem kernel_roots : Shown Γ (fun i => (p i).onKernel) (fun i => (p i).x.roots) :=
  Word.congr (h.kernel _ h.cover) fun i =>
    congrArg (Codec.permutation _).list.put (p i).lift_root.symm

variable (a : ∀ i, Fin (p i).k) (ha : Num Γ (fun i => (a i).val))
include ha

theorem null_list : Shown Γ (fun i => (p i).onKernel) (fun i => (p i).x.nullList (a i)) :=
  Word.congr (h.rowGens a ha) fun i =>
    congrArg (Codec.permutation _).list.put ((p i).lift_null (a i)).symm

theorem null_node : Shown Γ (fun i => (p i).onKernel)
    (fun i => ((p i).x.nullNode (a i)).gens) :=
  Atom.Pointwise.reduced (fun i => (p i).onKernel) (fun i => (p i).x.nullList (a i))
    h.degree (h.null_list a ha)

theorem row_weight : Num Γ (fun i => (p i).x.rowWeight (a i)) :=
  Weight.total (fun i => (p i).onKernel) (fun i => (p i).x.roots)
    (fun i => (p i).x.roots_eq) (fun i => (p i).x.nullNode (a i))
    h.degree h.kernel_roots (h.null_node a ha)

theorem row_height [∀ i, Finite (p i).G] (o : Operations) :
    Num Γ (fun i => ((p i).x.rowRun (a i)).levels) :=
  (GI.RAM.Quartic.Aligned.Common.Schedule.Iteration.filtration (advances o)
    (fun i => (p i).rowTask (a i)) h.degree h.kernel_roots (h.null_node a ha)).1

end Known
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

