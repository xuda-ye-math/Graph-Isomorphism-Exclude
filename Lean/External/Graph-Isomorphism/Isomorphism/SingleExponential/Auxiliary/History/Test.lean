module

public import Isomorphism.SingleExponential.Auxiliary.History.Span
public import Isomorphism.SingleExponential.Auxiliary.Basis.Specified
public import GIReduce.Auxiliary.SingleExponential.History.Accepted

@[expose] public section

/-!
# Physical common projection tests

The reader first solves the two corrections at a prescribed label.
The corrected vector determines the recovered common unit uniquely
by injectivity of regular evaluation.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.SingleExponential.History

namespace Port

structure Point (q : Port) where
  C : Subalgebra q.F q.M
  rows : Rows C q.t
  y : q.Mˣ

namespace Point

variable {q : Port} (u : q.Point)

abbrev e := q.pull u.rows
abbrev target := q.R.read u.y.val
abbrev reader := q.R.reader q.A u.C u.y q.f.support q.d q.b q.f.coeff.2 u.e.2
abbrev pair (g : q.G) := Side.specified (A := q.A) q.d q.b q.f.coeff.2 u.e.2 q.R.x u.target g
abbrev accepts := GI.Auxiliary.SingleExponential.History.accepts q.f.gens u.reader
abbrev trial := q.f.support.update q.f.gens q.f.full u.reader
abbrev Origin := q.f.support.Origin u.C u.y q.f.gens

theorem present (g : q.G) : (u.pair g).isSome = (u.reader.get g).isSome :=
  (Option.isSome_map ..).symm

theorem found (g : q.G) (z : q.Mˣ) (hz : u.reader.get g = some z) :
    ∃ v, u.pair g = some v ∧ push q.R.x (q.A.matrix (g,v.1)) = q.R.read z.val := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hz
  exact ⟨v,hv,q.R.recover_eq u.C u.y _ (Side.specified_some _ _ _ _ _ _ _ hv)⟩

end Point

end Port

structure Test {α : Type} (Γ : Formula.Context α) (q : α → Port)
    (u : ∀ i, (q i).Point) : Prop where
  input : Visible Γ q
  rows : Word Γ (fun i => (q i).rows (u i).rows.list)
  y : Word Γ (fun i => (q i).vec (u i).y.val)

namespace Test

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Port} {u : ∀ i, (q i).Point} (h : Test Γ q u)
include h

theorem weaken {e : β → α} (k : Inclusion Γ Δ e) :
    Test Δ (fun j => q (e j)) (fun j => u (e j)) :=
  ⟨h.input.weaken k,h.rows.weaken k,h.y.weaken k⟩

theorem reindex (e : β → α) : Test (Γ.reindex e) (fun j => q (e j)) (fun j => u (e j)) :=
  h.weaken (e := e) ⟨id,fun _ _ => rfl⟩

theorem liftFin (k : α → ℕ) : Test (Γ.bindFin k) (fun z => q z.1) (fun z => u z.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem pull : Correction Γ (fun i => (q i).b) (fun i => (u i).e.2) :=
  h.input.pull (fun i => (u i).rows) h.rows

theorem target : Word Γ (fun i => (q i).signal (u i).target) :=
  h.input.read.apply _ h.y

theorem get (j : ∀ i, Fin (q i).f.gens.length) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector (q i).op ((q i).A.action ((q i).f.gens.get (j i))).val) :=
  h.input.read.target.endBasis.image (l := fun i => (q i).f.gens)
    (fun i g => ((q i).A.action g).val) h.input.gens j hj

theorem identity : Word Γ (fun i => vector (q i).op ((q i).A.action 1).val) :=
  h.input.read.target.endRing.one.congr fun i => by rw [map_one]; rfl

variable (g : ∀ i, (q i).G)
    (hg : Word Γ (fun i => vector (q i).op ((q i).A.action (g i)).val))
include hg

theorem pair :
    Word Γ (fun i => pairCode (q i).f.coeff.2 (u i).e.2 ((u i).pair (g i))) :=
  h.input.coeff.specified (A := fun i => (q i).A) h.pull
    (fun i => (q i).R.x) (fun i => (u i).target) h.input.x h.target g hg

theorem present : Num Γ (fun i => bit (((u i).reader.get (g i)).isSome = true)) :=
  (pair_present (h.pair g hg)).congr fun i => by rw [(u i).present]

theorem recover (z : ∀ i, (q i).Mˣ) (hz : ∀ i, (u i).reader.get (g i) = some (z i)) :
    Word Γ (fun i => (q i).vec (z i).val) := by
  choose v hv he using fun i => (u i).found (g i) (z i) (hz i)
  have t := (pair_values (h.pair g hg) v hv).1
  have a := h.input.coeff.corrected (A := fun i => (q i).A) g hg (fun i => (v i).1) t
  apply h.input.read.back (fun i => (q i).R.faithful) (fun i => (z i).val)
  exact (h.input.read.target.eval _ a _ h.input.x).congr fun i =>
    congrArg (q i).signal (he i)

end Test

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
