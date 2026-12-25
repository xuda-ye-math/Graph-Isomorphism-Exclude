module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Cell
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Conjugation
public import Isomorphism.First.Quartic.Ordinary.Layers.Compose

@[expose] public section

/-!
# Projecting the two vectors and addressing the last homogeneous calls
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers

open GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open Affine.Induced

variable {α : Type} {Γ : Formula.Context α}
    {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}

structure Recorded (Γ : Formula.Context α) (T : ∀ d, 5 ≤ d → Tables.Reduction r d)
    (z : α → Board) : Prop where
  ready : Ready Γ T (fun i => (z i).s)
  data : Affine.Data Γ (M := fun i => (z i).b.M) (fun i => (z i).b.u) (fun i => (z i).b.x)
  last : Affine.Principal.Recorded Γ (M := fun i => (z i).b.M)
    (fun i => (z i).b.u) (fun i => (z i).C)
  source : Word Γ (fun i => Elimination.row (z i).b.M.coords.tests (z i).pair.source)
  target : Word Γ (fun i => Elimination.row (z i).b.M.coords.tests (z i).pair.target)
  clean : ∀ i, (z i).s.valid (z i).plan

/-- For any row and column selected by the batch loop, only the two
nonzero vectors are new input to the last homogeneous operation. -/
def HandlesPairs (Γ : Formula.Context α) (z : α → Board) : Prop :=
  ∀ {β : Type} (Δ : Formula.Context β) (e : β → α) (a : Γ.Key → Δ.Key),
    (∀ i b, Δ.val (a i) b = Γ.val i (e b)) →
    ∀ y : ∀ i, (z (e i)).C.child.VectorPair,
    Word Δ (fun i => Elimination.row (z (e i)).C.child.coords.tests (y i).source) →
    Word Δ (fun i => Elimination.row (z (e i)).C.child.coords.tests (y i).target) →
    (∀ i, (z (e i)).s.valid ((z (e i)).A (y i))) →
    Plays Δ (fun i => (z (e i)).s.trace ((z (e i)).A (y i)))
      (fun i => Solvable.reply (z (e i)).u (((z (e i)).A (y i)).run (z (e i)).s.f))

variable {z : α → Board}

theorem HandlesPairs.pull (g : HandlesPairs Γ z)
    {β : Type} {Δ : Formula.Context β} (e : β → α) (a : Γ.Key → Δ.Key)
    (he : ∀ i b, Δ.val (a i) b = Γ.val i (e b)) :
    HandlesPairs Δ (fun i => z (e i)) := by
  intro γ Λ f b hf
  exact g Λ (e ∘ f) (b ∘ a) (fun i c => (hf _ _).trans (he _ _))

namespace Recorded

variable (h : Recorded Γ T z)

include h

theorem pull {β : Type} {Δ : Formula.Context β} (e : β → α) (a : Γ.Key → Δ.Key)
    (he : ∀ i b, Δ.val (a i) b = Γ.val i (e b)) :
    Recorded Δ T (fun i => z (e i)) :=
  ⟨h.ready.pull e a he,h.data.pull e a he,h.last.pull e a he,
    h.source.pull e a he,h.target.pull e a he,fun i => h.clean (e i)⟩

theorem reindex {β : Type} (e : β → α) : Recorded (Γ.reindex e) T (fun i => z (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem length : Num Γ (fun i => (z i).C.reps.length) :=
  count h.data (fun i => (z i).b.view) h.last

theorem permuted :
    PermList Γ (fun i => (z i).b.M.gens.map (z i).C.outer.toPerm) := by
  let l := fun i => (z i).b.M.gens
  let n := fun i => (l i).length
  have g := Atom.Probe.entries (l := l) (f := fun i => (z i).b.u)
    h.data.perms h.data.degree
  apply Atom.Probe.mapTables (l := l) (fun i => (z i).C.outer.toPerm)
    (Atom.Probe.count (l := l) (f := fun i => (z i).b.u) h.data.perms)
  exact outer (h.data.liftFin n) (fun i => (z i.1).b.view)
    (h.last.pull Sigma.fst some (fun _ _ => rfl)) (fun i => (l i.1).get i.2) g

variable (a b : ∀ i, (z i).Row)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))

include ha in
theorem left : Word Γ (fun i => Elimination.row (z i).C.child.coords.tests
    ((z i).left (a i))) :=
  row h.data (fun i => (z i).b.view) h.last a ha (fun i => (z i).pair.source) h.source

include hb in
theorem right : Word Γ (fun i => Elimination.row (z i).C.child.coords.tests
    ((z i).right (b i))) :=
  row h.data (fun i => (z i).b.view) h.last b hb (fun i => (z i).pair.target) h.target

include ha hb in
theorem trivial : Num Γ (fun i => bit ((z i).trivial (a i) (b i))) :=
  anyZero (M := fun i => (z i).C.child) (fun i => (z i).left (a i))
    (fun i => (z i).right (b i)) (h.left a ha) (h.right b hb)

end Recorded

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
