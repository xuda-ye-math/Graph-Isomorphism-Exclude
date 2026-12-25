module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Display

@[expose] public section

/-!
# Displaying one comparison on the smaller alphabet

Retain the original labels alongside their restrictions to supply
the generator action on the padded diagonal. Readback uses the
inverse conversion on this subgroup.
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

open GI.Auxiliary.Normalization GI.Position.BudgetTest


open Synchronization.SmallRoot

namespace IdealBatch

variable {α β : Type} {Γ : Context α} {Δ : Context β} {w : α → Site}
   {a : ∀ i, Part (w i)} {r : Hand} {x : ∀ i, IdealBatch (a i) r}

namespace Shown

variable (h : Shown Γ x)
include h

theorem images : PermList Γ (fun i => (x i).gens.map
    ((x i).A.action.comap (x i).embed).toPerm) := by
  have e := AnchorRAM.Moving.original (fun i => (a i).centerGens (x i).A)
    (fun i => (x i).top) h.deck.degree h.centerGens h.dom
  have u : PermList Γ (fun i => ((x i).gens.map (x i).embed).map (a i).q.u) := by
    apply Word.congr e
    intro i
    apply congrArg (Codec.permutation _).list.put
    exact (List.map_map (f := (x i).embed) (g := (a i).q.u) (l := (x i).gens)).symm
  apply Word.congr (h.listed.action.list h.deck.degree
    (fun i => (x i).gens.map (x i).embed) u)
  intro i
  apply congrArg (Codec.permutation _).list.put
  exact List.map_map (f := (x i).embed) (g := (x i).A.action.toPerm) (l := (x i).gens)

variable (j : ∀ i, (x i).D.Index) (t : ∀ i, Fin (x i).tails.length)

theorem input (hj : Num Γ (fun i => (j i).val)) (ht : Num Γ (fun i => (t i).val)) :
    IdealJob.Visible Γ (fun i => (x i).input (j i) (t i)) := by
  let n := fun i => (x i).A.n
  have m := IdealRAM.base h.listed (fun i => (x i).pin.unit)
  have b := h.listed.known.toView.localCorner r (fun i => (x i).center) m
  have e := AnchorRAM.Moving.restricted (fun i => (a i).centerGens (x i).A)
    (fun i => (x i).top) h.deck.degree h.centerGens h.dom
  refine ⟨⟨b.algebra,h.listed.action.count⟩,AnchorRAM.Domain.degree h.dom,e,h.images,?_,?_⟩
  · exact IdealRAM.entry (h.listed.liftFin n) (h.deck.liftFin n)
      (fun z => (x z.1).le) (fun z => (x z.1).pin.unit)
      false (fun z => (x z.1).D.rep (j z.1)) (Word.liftFin (h.deck.rep j hj) n)
      Sigma.snd (Num.finIndex Γ n)
  · exact IdealRAM.entry (h.listed.liftFin n) (h.deck.liftFin n)
      (fun z => (x z.1).le) (fun z => (x z.1).pin.unit)
      true (fun z => (x z.1).tails.get (t z.1)) (Word.liftFin (h.tail t ht) n)
      Sigma.snd (Num.finIndex Γ n)

theorem convert : EqualizerRAM.Convert Γ
    (fun i => ((x i).input (j i) (t i)).job.u)
    (fun i => (a i).q.u.comp (x i).embed) :=
  AnchorRAM.Moving.convert (fun i => (a i).centerGens (x i).A)
    (fun i => (x i).top) h.deck.degree h.centerGens h.dom

theorem power : Num Γ (fun i => 2 ^ ((x i).input (j i) (t i)).job.degree) := by
  apply (Cap.capped h.exp (AnchorRAM.Domain.degree h.dom)).congr
  intro i
  apply min_eq_right
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rw [Fintype.card_fin]
  have := (x i).less
  omega

end Shown

end IdealBatch

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
