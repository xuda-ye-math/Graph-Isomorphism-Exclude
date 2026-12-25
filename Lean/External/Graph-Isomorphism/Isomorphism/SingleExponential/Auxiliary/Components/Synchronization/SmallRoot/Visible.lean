module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Send
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Price

@[expose] public section

/-!
# Physical replay of a failed radical test

Flatten source and tail indices for the smaller jobs. On return, read
the corresponding segment of the archive once per requested table
cell, convert the labels, and restore the destination test.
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

variable {c : ℕ} (h : Shown Γ x) (p : ∀ i, (x i).Price c)
include h

theorem inputs : Site.Fresh.Inputs Γ (fun i => ((x i).board (p i)).fresh) := by
  refine ⟨h.deck.size.mul h.length,?_⟩
  intro β Δ e f k hk
  have n := h.length.weaken f
  have hj := Atom.Prime.divide hk n
  have ht := (hk.sub (n.mul hj)).congr fun i => Nat.mod_eq_sub_mul_div.symm
  let j := fun i => ((x (e i)).position (k i)).1
  let t := fun i => ((x (e i)).position (k i)).2
  have b := (h.weaken f).input j t hj ht
  exact ⟨b.read,b.degree,(h.weaken f).power j t⟩

variable {u : ∀ i, (x i).Raw}
    (log : Site.Fresh.Returned Γ (fun i => ((x i).board (p i)).fresh) u)

include log in
theorem replies {e : β → α} (f : Inclusion Γ Δ e)
    (j : ∀ i, (x (e i)).D.Index) (hj : Num Δ (fun i => (j i).val)) :
    Word (Δ.bindFin fun i => (x (e i)).tails.length) (fun z =>
      Solvable.reply ((a (e z.1)).q.u.comp (x (e z.1)).embed)
        ((x (e z.1)).reply (u (e z.1)) (j z.1) z.2)) := by
  let n := fun i => (x (e i)).tails.length
  have b : Inclusion Γ (Δ.bindFin n) (e ∘ Sigma.fst) :=
    ⟨some ∘ f.port,fun k z => f.value k z.1⟩
  have index := (Num.finIndex Δ n).add (((h.length.weaken f).mul hj).liftFin n)
  have raw := log.get b (fun z => finProdFinEquiv (j z.1,z.2)) index
  apply ((h.weaken b).convert (fun z => j z.1) Sigma.snd).reply
  apply raw.congr
  intro z
  let y := x (e z.1)
  let W := fun k (g : y.Packet k) => Solvable.reply (y.input k.1 k.2).job.u g.answer
  exact (Grid.output (A := y.Packet) (u (e z.1)) W (j z.1) z.2).symm

include log in
theorem problem : SmallTable.Visible Γ (fun i => (x i).problem (u i)) := by
  have l := h.listed.known.labels
  refine ⟨h.deck.degree,h.exp,h.deck.size,l,
    h.deck.shown.list h.deck.degree (fun i => (a i).q.gens) l,?_⟩
  intro β Δ e f j k hj hk
  have v := h.weaken f
  exact PassiveRAM.cell (fun i => (a (e i)).q.u) (fun i => (x (e i)).embed)
    (fun i => (x (e i)).passiveList) v.passive v.deck
    (fun i => (x (e i)).tails) v.tailDeck.representatives k hk
    (fun i => (x (e i)).reply (u (e i)) (j i)) (h.replies p log f j hj) j hj

theorem visible : FreshBoard.Visible Γ (fun i => (x i).board (p i)) := by
  refine ⟨h.inputs p,?_⟩
  intro β e r l
  exact SmallTable.solver.physical ((h.reindex e).problem (fun i => p (e i)) l)

end Shown

end IdealBatch

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
