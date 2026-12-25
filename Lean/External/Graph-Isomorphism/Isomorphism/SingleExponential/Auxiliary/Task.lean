module

public import GIMachine.Auxiliary.SingleExponential.Reply
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Span.Aligned
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Solver

@[expose] public section

/-!
# Span requests attached to a mixed row

The letter set used for the group bound may be strictly smaller than
the ambient numbering used to evaluate projective lifts. The tail is
arbitrary in the original ambient group. Its inverse linear map is
computed by solving a displayed system over the prime field.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image GI.Faithful
open First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra GI.Auxiliary.SingleExponential

structure Task where
  x : Prime.Job
  H : Subgroup x.N.A.ambient
  gens : List H
  top : listGroup gens = ⊤
  X : Type
  [letters : Fintype X]
  [decX : DecidableEq X]
  domain : Tables.Subset.Domain X
  action : H →* Equiv.Perm X
  faithful : Function.Injective action
  rs : List x.N.V
  ts : List x.N.V
  z : x.N.A.ambient

namespace Task

attribute [instance] letters decX

variable (b : Task)

abbrev back := (b.x.N.D.action.act b.z).symm

def input : GI.Auxiliary.Input (ZMod b.x.B.p) b.H b.X b.x.N.V b.x.N.C where
  letters := b.domain
  action := b.action
  faithful := b.faithful
  gens := b.gens
  top := b.top
  D := b.x.N.D.pull b.H.subtype
  m := b.x.N.m
  n := b.x.N.n
  a := b.x.N.a
  b := b.x.b
  source := b.rs
  target := b.ts.map b.back

theorem correct : b.input.solutions = b.x.N.D.alignSet b.H
    (rowSpan (ZMod b.x.B.p) b.rs) (rowSpan (ZMod b.x.B.p) b.ts) b.z := by
  ext g
  change b.x.N.D.aligns _ (rowSpan (ZMod b.x.B.p) (b.ts.map b.back.toLinearMap)) g.val ↔
    b.x.N.D.aligns _ _ (g.val * b.z)
  rw [rowSpan_map]
  exact (b.x.N.D.tail_iff _ _ _ _).symm

abbrev u := b.x.amb.comp b.H.subtype

theorem injective : Function.Injective b.u :=
  (EqualizerRAM.ambient_faithful b.x.N.R b.x.B.v).comp b.H.subtype_injective

def job : Job :=
  let := b.x.N.A.ambientEq
  { p := b.x.B.p
    G := b.H
    X := b.X
    V := b.x.N.V
    C := b.x.N.C
    q := b.input
    n := b.x.a.width
    u := b.u
    faithful := b.injective }

end Task

variable {α : Type} {Γ : Context α} {t : α → Task}

structure Visible (Γ : Context α) (t : α → Task) : Prop where
  seen : Prime.Seen Γ (fun i => (t i).x)
  faithful : ∀ i, Span.Faithful (t i).x
  source : Word Γ (fun i => (t i).x.rows (t i).rs)
  target : Word Γ (fun i => (t i).x.rows (t i).ts)
  tail : Scan.Table Γ (fun i => (t i).x.amb (t i).z)
  size : Num Γ (fun i => (t i).x.a.width)
  generators : PermList Γ (fun i => (t i).gens.map (t i).u)

namespace Visible

variable (h : Visible Γ t)
include h

theorem transported : Word Γ (fun i => (t i).x.rows ((t i).ts.map (t i).back)) := by
  let x := fun i => (t i).x
  let l := fun i => (t i).ts
  have m := Span.entries (x := x) (l := l) h.seen h.target
  let s := fun i => (l i).length
  have one := (Span.exposed h.seen h.faithful).one
  have w := Span.undo (h.seen.liftFin s) (fun z => (t z.1).z) (fun _ => 1)
    (h.tail.liftFin s) (one.liftFin s) (fun z => (l z.1).get z.2) m.entries
  apply Span.rows (x := x)
  apply Archive.map l (fun i => (t i).back) m.count
  apply w.congr
  intro i
  rw [GI.Position.Batches.Context.move_basic]
  rfl

theorem tests : Tests Γ (fun i => (t i).job) := by
  intro β Δ e k he g hg
  exact Span.correction (h.seen.pull e k he) UnitRAM.serves (fun i => h.faithful (e i))
    (fun i => (t (e i)).rs) (fun i => (t (e i)).ts.map (t (e i)).back)
    (h.source.pull e k he) (h.transported.pull e k he) (fun i => (g i).val) hg

theorem fits {cap : α → ℕ} (hc : Num Γ cap) :
    Num Γ (fun i => bit (Nat.card (t i).H ≤ cap i)) := by
  let : ∀ i, DecidableEq (t i).x.N.A.ambient := fun i => (t i).x.N.A.ambientEq
  exact ScanRAM.affordable (fun i => (t i).u) (fun i => (t i).injective)
    (fun i => (t i).gens) h.size hc h.generators (fun i => (t i).top)

theorem small {cap : α → ℕ} (hc : Num Γ cap) (bound : ∀ i, Nat.card (t i).H ≤ cap i) :
    Word Γ (fun i => (t i).job.encode
      (Small.solve (t i).job.q (t i).job.e (cap i) (bound i))) :=
  small_word h.tests h.size hc bound h.generators

end Visible
end GI.RAM.Auxiliary.SingleExponential.Mixed
