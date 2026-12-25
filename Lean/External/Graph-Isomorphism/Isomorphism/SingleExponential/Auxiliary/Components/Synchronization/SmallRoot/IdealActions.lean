module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.IdealEntries
public import Isomorphism.SingleExponential.Auxiliary.Central.Native

@[expose] public section

/-!
# The two correction tables and column movement

The first algebra acts on every individual entry. A basis element
of the opposite matrix algebra acts by ordinary left multiplication.
The listed permutations select the source column of each output entry.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite IdealTest

open Formula First First.Image GI.Faithful GI.RAM.Quartic BasisRAM
open First.Quartic.Inflation Affine.Mixed

namespace IdealJob

variable {α : Type} {Γ : Formula.Context α} {q : α → IdealJob}

namespace Data

variable (h : Data Γ q)
include h

theorem diagonal (x : ∀ i, Fin (q i).k → (q i).C)
    (hx : Word (Γ.bindFin fun i => (q i).k) (fun z => vector (q z.1).b (x z.1 z.2))) :
    Word Γ (fun i => vector (q i).v (Matrix.diagonal (x i))) := by
  apply h.assemble
  intro β Δ e u a b ha hb
  have w := Lifts.readFin hx e u.port u.value a ha
  apply (Word.iteEq ha hb w ((h.weaken u).algebra.zero)).congr
  intro i
  simp only [Matrix.diagonal_apply,Fin.ext_iff]
  split <;> rfl

theorem scalar (c : ∀ i, (q i).C) (hc : Word Γ (fun i => vector (q i).b (c i)))
    (M : ∀ i, (q i).Mat) (hw : Word Γ (fun i => vector (q i).v (M i))) :
    Word Γ (fun i => vector (q i).v (op (c i) • M i)) := by
  apply h.assemble (fun i => op (c i) • M i)
  intro β Δ e u a b ha hb
  exact (h.algebra.weaken u).mul (fun i => M (e i) (a i) (b i)) (fun i => c (e i))
    ((h.weaken u).get (fun i => M (e i)) (hw.weaken u) a b ha hb) (hc.weaken u)

theorem left :
    Word Γ (fun i => Double.series (q i).job.left) := by
  let m := fun i => (q i).m
  let d := fun z : Σ i, Fin (m i) => (q z.1).d
  have t := h.liftFin m
  apply data (a := fun i => (q i).b) (b := fun i => (q i).v) h.algebra.size
  apply t.shape.collect
  have r := t.liftFin d
  exact r.scalar _ ((t.base.entry Sigma.snd (Num.finIndex Γ m)).liftFin d) _
    (r.shape.entry Sigma.snd (Num.finIndex _ d))

set_option maxRecDepth 2048 in
theorem right :
    Word Γ (fun i => Double.series (q i).job.right) := by
  let d := fun i => (q i).d
  let n := fun z : Σ i, Fin (d i) => (q z.1).d
  have t := h.liftFin d
  apply data (p := fun i => (q i).p) (A := fun i => RowOps (Fin (q i).k) (q i).C)
    (V := fun i => (q i).Mat) (a := fun i => (q i).v.map (opLinearEquiv (ZMod (q i).p)))
    (b := fun i => (q i).v) h.shape.size
  apply t.shape.collect
  have r := t.liftFin n
  exact r.ring.mul _ _ ((t.shape.entry Sigma.snd (Num.finIndex Γ d)).liftFin n)
    (r.shape.entry Sigma.snd (Num.finIndex _ n))

theorem moved (g : ∀ i, (q i).G)
    (hg : Scan.Table Γ (fun i => (q i).ρ.toPerm (g i)))
    (M : ∀ i, (q i).Mat) (hw : Word Γ (fun i => vector (q i).v (M i))) :
    Word Γ (fun i => vector (q i).v (IdealTest.shift (q i).ρ (g i) (M i))) := by
  apply h.assemble (fun i => IdealTest.shift (q i).ρ (g i) (M i))
  intro β Δ e u a b ha hb
  have p : Scan.Table Δ (fun i => (q (e i)).ρ.toPerm (g (e i))) := Word.weaken hg u
  exact (h.weaken u).get (fun i => M (e i)) (hw.weaken u) a
    (fun i => (q (e i)).ρ.toPerm (g (e i)) (b i)) ha (p.apply (j := b) hb)

theorem lifted (g : ∀ i, (q i).G)
    (hg : Scan.Table Γ (fun i => (q i).ρ.toPerm (g i))) :
    Word Γ (fun i => (q i).job.lift (g i)) := by
  let d := fun i => (q i).d
  have t := h.liftFin d
  have w := h.shape.collect (fun i => (q i).v) (fun i => IdealTest.shift (q i).ρ (g i))
    (t.moved (fun z => g z.1) (hg.liftFin d) _ (t.shape.entry Sigma.snd (Num.finIndex Γ d)))
  exact w.congr fun i => (Double.Base.matrix (q i).v (IdealTest.shift (q i).ρ (g i))).symm

end Data

end IdealJob

end GI.RAM.Auxiliary.SingleExponential.Components
