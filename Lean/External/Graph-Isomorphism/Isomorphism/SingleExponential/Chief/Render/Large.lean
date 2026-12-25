module

public import Isomorphism.SingleExponential.Chief.Render.Sites
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Tuple
public import GIMachine.Quartic.Affine.TopOnly.Columns
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Address

@[expose] public section

/-!
# Rendering the lift of an even tuple in the system numbering
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
attribute [local irreducible] Frame.Chief.letterCount

open Mixed.EvaluationRAM.Header Mixed LabelScheme

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

private theorem numberedLift {p d m n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : N.G →* Perm m} (v : Descent.View N u)
    (K : Subgroup N.G) (f : K →* Perm n) (s : List K) (t : Perm n) :
    GI.Faithful.Lifts.preimage (u.comp K.subtype) (MonoidHom.id _) f s t =
      GI.Faithful.Lifts.preimage (N.numbered.toPerm.comp K.subtype) (MonoidHom.id _) f s t := by
  have hm := v.size
  subst m
  have he := v.numbered_eq
  subst u
  rfl

private theorem extensionTable {m : α → ℕ} {B : ∀ i, Fin 4 → Finset (Fin (m i))}
    {t : ∀ i, Product (B i)} (s : Atoms.Table Γ B) (v : Atoms.TupleVisible Γ B t) :
    Scan.Table Γ (fun i => Atoms.extendTuple (B i) (t i)) := by
  apply Scan.table s.size
  apply ((s.liftFin m).target (t := fun u => t u.1)
    (v.weaken (under Γ m)) Sigma.snd (Num.finIndex Γ m)).congr
  exact fun u => congrArg Fin.val (Atoms.extendTuple_apply _ _ u.2).symm

namespace Parsed

variable (h : Parsed Γ z r) (g : ∀ i, ((z i).atom (r i)).group)
    (w : ∀ i, ((z i).atom (r i)).table.AmbientAt)
    (hw : Motion Γ (fun i => (z i).evalCell (r i) (g i)) w)
    (j : ∀ i, ((z i).atom (r i)).Big) (hj : Active Γ z (fun i => (j i).val))

include h hw hj

theorem tupleVisible :
    Atoms.TupleVisible Γ (fun i => ((z i).atom (r i)).labels (j i))
      (fun i => ((z i).atom (r i)).tupleAt (w i) (j i)) := by
  intro β Δ e inc t ht
  let a := fun i => (z (e i)).atom (r (e i))
  let y := fun i => (⟨(t i).1,((a i).tupleAt (w (e i)) (j (e i)) (t i).1).val (t i).2⟩ :
    RetainedLetters ((a i).labels (j (e i))))
  have l := h.weaken inc
  have st := l.siteLetter (fun i => g (e i)) (fun i => j (e i)) (hj.weaken inc) t ht
  have im := hw.outer inc (fun i => (a i).letter (j (e i)) (t i)) st
  exact l.letterAt (fun i => g (e i)) (fun i => j (e i)) y
    (Spectral.At.congr im fun i => (a i).table.projection_outer (w (e i))
      ⟨j (e i),(t i).1⟩ (t i).2)

theorem targetTable :
    Scan.Table Γ (fun i => ((z i).atom (r i)).targetPerm (w i) (j i)) := by
  exact extensionTable (B := fun i => ((z i).atom (r i)).labels (j i))
    (t := fun i => ((z i).atom (r i)).tupleAt (w i) (j i))
    (h.table (here Γ) _ hj (fun i => ((z i).atom (r i)).compressed (j i)))
    (h.tupleVisible g w hw j hj)

theorem bigWord : Scan.Table Γ (fun i => (z i).u
    (((z i).atom (r i)).largeLift (w i) (j i)).val) := by
  let a := fun i => (z i).atom (r i)
  let n := fun i => (z i).C.letterCount (j i).val (z i).main ((a i).compressed (j i))
  let K := fun i => (z i).C.slotFix (j i).val
  let u := fun i => (z i).u.comp (K i).subtype
  let f := fun i => (z i).C.letterPerm (j i).val (z i).main ((a i).compressed (j i))
  let s : ∀ i, List (K i) := fun i => (z i).C.activeGenerators (j i).val
  let k := fun i => (s i).length
  have hn := h.shown.layers.factorLetters _ hj h.shown.degree (fun i => (z i).main)
    (fun i => (a i).compressed (j i))
  have hs : PermList Γ (fun i => (s i).map (u i)) := h.shown.layers.activeGens _ hj
  have hv := Atom.Probe.entries (l := s) (f := fun i => u i) hs h.shown.data.degree
  have ht : PermList Γ (fun i => (s i).map (f i)) := by
    apply ChiefScan.permList s (fun i => f i) (Atom.Probe.count (l := s) (f := fun i => u i) hs)
    exact (h.liftFin k).natural (fun x => (j x.1).val) (hj.liftFin k)
      (fun x => (a x.1).compressed (j x.1)) (fun x => (s x.1).get x.2) hv
  have b := TopOnly.Columns.pick u (fun i => MonoidHom.id (Perm (n i))) f s
    h.shown.data.degree hn hs ht (fun i => (a i).targetPerm (w i) (j i))
    (h.targetTable g w hw j hj)
  apply Word.congr b
  intro i
  exact congrArg (fun x => (Codec.permutation (z i).m).put (u i x))
    (numberedLift (z i).view (K i) (f i) (s i) ((a i).targetPerm (w i) (j i)))

end Parsed

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
