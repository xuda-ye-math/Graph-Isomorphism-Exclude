module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Sides

@[expose] public section

/-!
# Displaying the first factor inside a center stabilizer

The tag of the displayed frame decides whether it has parts. With parts,
the first block is read from the displayed masks and the commutators of
the supported generators are computed from the displayed generators of the
center stabilizer.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open GI.Auxiliary.SingleExponential.Operators

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Double.Site Double.Site.Prepared
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Part
open Adaptive First.Quartic.Inflation Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

theorem firstSides_renders : firstSides.Renders := by
  intro c α Γ w d f a r B v u
  let P := fun i => DomainWire.hasParts (d i)
  apply cases_word (P := P) (DomainWire.tag d v.masks)
  · let e := @Subtype.val α P
    choose b hb using fun j : Subtype P =>
      Partition.of_parts (w := w (e j)) (d (e j)) j.property
    have m : Word (Γ.reindex e) (fun j => DomainWire.packet (b j).d (b j).three) :=
      (v.masks.reindex e).congr fun j => by rw [Function.comp_apply,hb]; rfl
    have three := (DomainWire.read (d := fun j => (b j).d) (e := fun j => (b j).three) m).2
    have dom : AnchorRAM.Domain (Γ.reindex e) (fun j => (b j).three)
        (fun _ => Parts.first) :=
      (three.get (fun _ => 0) (Num.const _ 0)).congr fun j => by
        simp [Display.domain, Parts.first]
    have hl : PermList (Γ.reindex e) (fun j => ((a (e j)).centerGens (B (e j))).map
        (AnchorRAM.Moving.labels (Tree.centerStab (B (e j))))) := by
      apply Word.congr (Synchronization.Tree.rootCenterGensWord (u.reindex e))
      intro j
      apply congrArg (Codec.permutation _).list.put
      have e1 : ((a (e j)).centerGens (B (e j))).map (Tree.centerStab (B (e j))).subtype =
          Tree.rootCenterGens (B (e j)) (a (e j)).q.gens (a (e j)).q.top :=
        Covering.inside_map _ _ _
      exact (congrArg (List.map (a (e j)).q.u) e1).symm.trans
        (List.map_map (g := (a (e j)).q.u) (f := (Tree.centerStab (B (e j))).subtype)
          (l := (a (e j)).centerGens (B (e j))))
    have cm := AnchorRAM.Moving.commutators (fun j => (a (e j)).centerGens (B (e j)))
      (v.frame.degree.reindex e) hl dom
    apply Word.congr cm
    intro j
    apply congrArg (Codec.permutation _).list.put
    change _ = ((a (e j)).sideAt (B (e j)) (d (e j))).map _
    rw [hb j]
    exact (List.map_map (g := (a (e j)).q.u) (f := (Tree.centerStab (B (e j))).subtype)
      (l := Centers.commutators (b j).three (Tree.centerStab (B (e j)))
        ((a (e j)).centerGens (B (e j))) Parts.first)).symm
  · let e := @Subtype.val α (fun i => ¬ P i)
    choose t ht using fun j : {i // ¬ P i} =>
      Partition.no_parts (w := w (e j)) (d (e j)) j.property
    apply Word.congr (PermList.empty (Γ := Γ.reindex e) (fun j => Fintype.card (w (e j)).j.X))
    intro j
    apply congrArg (Codec.permutation _).list.put
    change _ = ((a (e j)).sideAt (B (e j)) (d (e j))).map _
    rw [ht j]
    rfl

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
