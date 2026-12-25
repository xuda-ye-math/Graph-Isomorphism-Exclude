module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.SidesRAM
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Visible

@[expose] public section

/-!
# Extracting the three displayed parts at a failed root

A trivial group makes a transitive demand a singleton. Its unit
source and displayed target then solve every root test. Thus a
failed root has a product display and both sides can be read
from its domain masks.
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


namespace RadicalCase

variable {C c : ℕ} {w : Site} {r : Hand} (x : RadicalCase C w r)

include x in
theorem nontrivial (h : Subsingleton w.x.K) : False := by
  let L := Tree.deckLevel x.A x.S.deck x.S.root.le
  apply x.n
  refine ⟨?_,?_⟩
  · intro i g _
    rw [h.elim g 1]
    exact ⟨_,L.nodeSource_one x.A.rules i⟩
  intro i
  obtain ⟨z,hz⟩ := L.nonempty i
  refine ⟨eqUnit (F := ZMod w.j.p) (L.fiber i z hz) (x.A.rules.V z),?_⟩
  intro y hy
  obtain ⟨g,e⟩ := x.A.trans z y
  rw [h.elim g 1,RightAction.act_one] at e
  subst y
  rw [eqUnit_symm_apply]
  exact x.A.rules.target z

def cut : w.Partition :=
  match x.d with
  | .trivial h => (x.nontrivial h).elim
  | .product pos k b small three lo hi => ⟨pos,k,b,small,three,lo,hi⟩

theorem cut_eq : x.d = x.cut.normal := by
  unfold cut
  split
  · exact (x.nontrivial ‹_›).elim
  · next e => exact e

theorem first : listGroup (firstSides.list x.d x.a x.S.child) =
    Cuts.active x.cut.three.parts (Tree.centerStab x.S.child) Parts.first := by
  rw [x.cut_eq]
  change listGroup (x.a.firstSide x.S.child x.cut.three) = _
  rw [firstSide,listGroup_map,Centers.commutators_eq _ _ _ (Covering.inside_top _ _ _)]

open First.Quartic.LabelScheme

theorem Shown.domain {α : Type} {Γ : Context α} {w : α → Site} {f : entries.Steps c}
    {x : ∀ i, RadicalCase C (w i) r} (h : Shown f Γ x) (s : Finset (Fin 3)) :
    AnchorRAM.Domain Γ (fun i => (x i).cut.three) (fun _ => s) := by
  have m : Word Γ (fun i => DomainWire.packet (x i).cut.d (x i).cut.three) :=
    h.input.masks.congr fun i => by rw [(x i).cut_eq]; rfl
  have d := (DomainWire.read (d := fun i => (x i).cut.d)
    (e := fun i => (x i).cut.three) m).2
  exact AnchorRAM.union h.input.frame.degree d (Word.const _ (roster s))

end RadicalCase

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
