module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Request
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Restore

@[expose] public section

/-!
# Displaying the two supported groups and their transversal

The passive group generators are computed by a point stabilizer
on the complementary side. Enumerate joint cosets by the index
bound from the three-part decomposition.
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

structure Shown {α : Type} (Γ : Context α) {w : α → Site}
    {a : ∀ i, Part (w i)} {r : Hand} (x : ∀ i, IdealBatch (a i) r) : Prop where
  listed : Listed Γ (fun i => (a i).q) r (fun i => (x i).A)
  deck : CoverRAM.Display Γ (fun i => (a i).q.u) (fun i => (x i).D)
  dom : AnchorRAM.Domain Γ (fun i => (x i).three) (fun i => (x i).d)
  other : AnchorRAM.Domain Γ (fun i => (x i).three) (fun i => (x i).dᶜ)
  exp : Num Γ (fun i => 2 ^ (w i).j.degree)

namespace Shown

variable (h : Shown Γ x)
include h

theorem weaken {e : β → α} (u : Inclusion Γ Δ e) :
    Shown Δ (fun i => x (e i)) :=
  ⟨h.listed.weaken u,h.deck.weaken u,Word.weaken h.dom u,Word.weaken h.other u,h.exp.weaken u⟩

theorem reindex (e : β → α) : Shown (Γ.reindex e) (fun i => x (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

theorem centerGens :
    PermList Γ (fun i => ((a i).centerGens (x i).A).map (AnchorRAM.Moving.labels (x i).H)) := by
  apply Word.congr (Synchronization.Tree.rootCenterGensWord h.listed)
  intro i
  apply congrArg (Codec.permutation _).list.put
  have e : ((a i).centerGens (x i).A).map (x i).H.subtype =
      Tree.rootCenterGens (x i).A (a i).q.gens (a i).q.top := Covering.inside_map _ _ _
  exact (congrArg (List.map (a i).q.u) e).symm.trans
    (List.map_map (g := (a i).q.u) (f := (x i).H.subtype)
      (l := (a i).centerGens (x i).A))

theorem supported {s : α → Finset (Fin 3)}
    (v : AnchorRAM.Domain Γ (fun i => (x i).three) s) :
    PermList Γ (fun i => ((x i).supported (s i)).map (a i).q.u) := by
  apply Word.congr (AnchorRAM.Moving.commutators (fun i => (a i).centerGens (x i).A)
    h.deck.degree h.centerGens v)
  intro i
  apply congrArg (Codec.permutation _).list.put
  exact (List.map_map (g := (a i).q.u) (f := (x i).H.subtype)
    (l := Centers.commutators (x i).three (x i).H
      ((a i).centerGens (x i).A) (s i))).symm

theorem passive : PermList Γ (fun i => (x i).passiveList.map (a i).q.u) :=
  Subfields.stabilizerListWord h.listed.action h.deck.degree
    (fun i => (x i).supported (x i).dᶜ) (h.supported h.other)
    (fun i => (x i).A.first) (Num.const _ 0)

theorem cap : Num Γ (fun i => Cuts.cap (w i).j.degree (x i).A.n) := by
  have n := h.listed.action.count
  have k := (h.exp.mul h.exp).mul n
  apply (((k.mul k).mul n).mul n).congr
  intro i
  dsimp only [Cuts.cap]
  rw [two_mul,pow_add,pow_two]

theorem tailDeck :
    CoverRAM.Display Γ (fun i => (a i).q.u) (fun i => (x i).tailDeck) :=
  CoverRAM.build (fun i => (a i).q.u) (fun i => (a i).q.faithful)
    (fun i => (a i).q.gens) (fun i => (a i).q.top)
    (fun i => (x i).body) (fun i => (x i).passiveList ++ (x i).supported (x i).d)
    (fun i => (x i).generated) (fun i => (x i).index)
    h.deck.degree h.cap h.listed.known.labels
    (Word.congr (h.passive.append (h.supported h.dom)) fun _ =>
      congrArg (Codec.permutation _).list.put List.map_append.symm)

theorem length : Num Γ (fun i => (x i).tails.length) :=
  h.tailDeck.size.congr fun i => (x i).tailDeck.size_eq

theorem tail (t : ∀ i, Fin (x i).tails.length) (ht : Num Γ (fun i => (t i).val)) :
    Scan.Table Γ (fun i => (a i).q.u ((x i).tails.get (t i))) :=
  Atom.Probe.get (l := fun i => (x i).tails) (f := fun i => (a i).q.u)
    h.tailDeck.representatives h.deck.degree (i := t) ht

end Shown

end IdealBatch

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
