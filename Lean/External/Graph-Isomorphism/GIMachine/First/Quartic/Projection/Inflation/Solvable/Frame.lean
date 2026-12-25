module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIMachine.Quartic.Elimination.Result
public import GIReduce.Algebra.Finite.Affine.Transport
public import GIReduce.Algebra.Finite.Selection.Run

@[expose] public section

/-!
# Numbered frames for solvable transport

A recursive call has a faithful ordered permutation base. The index of a
point is retained on every restriction. Vector rows use the supplied
separating tests, so the same representation works on subspaces and
on linear normal forms in quotients.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra

structure Frame where
  p : ℕ
  [prime : Fact p.Prime]
  P : Type
  [fin : Fintype P]
  [eq : DecidableEq P]
  N : GI.FiniteAlgebra.Dispatch.Frame.{0,0,0} p P
  n : ℕ
  e : P ≃ Fin n
  order : N.points.map e = List.finRange n

attribute [instance] Frame.prime Frame.fin Frame.eq

namespace Frame

variable (F : Frame)

abbrev view : Atom.View where
  G := F.N.G
  X := F.P
  D := {
    ρ := F.N.π
    faithful := F.N.faithful
    points := F.N.points
    covers := F.N.full
    nodup := List.Nodup.of_map F.e (by rw [F.order]; exact List.nodup_finRange _) }
  n := F.n
  e := F.e
  order := F.order

abbrev act := F.view.act

theorem faithful : Function.Injective F.act := F.view.faithful

theorem size : Fintype.card F.P = F.n := F.view.size

abbrev values := Elimination.values F.N.coords.tests

abbrev row := Elimination.row F.N.coords.tests

abbrev rows := Elimination.rows F.N.coords.tests

def images (g : F.N.G) := F.N.coords.gens.map (F.N.action.act g)

def matrices := Codec.nat.list.list.list.put
  (F.N.gens.map fun g => (F.images g).map F.values)

def restrict (s : List F.N.G) : Frame :=
  { F with N := F.N.restrict s }

theorem restrict_act (s : List F.N.G) :
    (F.restrict s).act = F.act.comp (listGroup s).subtype := rfl

def lower (C : F.N.Cut) : Frame :=
  { F with N := C.lower }

def upper (C : F.N.Cut) : Frame :=
  { F with N := C.upper }

end Frame

structure Job extends Frame where
  x : Dispatch.Affine N

namespace Job

variable (X : Job)

def restrict (s : List X.N.G) (g : X.N.G) : Job :=
  ⟨X.toFrame.restrict s, X.x.restrict s g⟩

def quotient (C : X.N.Cut) : Job := ⟨X.toFrame.upper C, X.x.onQuotient C⟩

def residual (C : X.N.Cut) (b : GeneratorCoset X.N.G)
    (hb : b.solutions = (X.x.onQuotient C).solutions) : Job :=
  ⟨(X.toFrame.lower C).restrict b.generators, X.x.residual C b hb⟩

def solve := X.x.solve (Dispatch.effective X.p X.P)

end Job

variable {α β : Type} {Γ : Context α} {Δ : Context β}

structure Data (Γ : Context α) (F : α → Frame) : Prop where
  prime : Num Γ (fun a => (F a).p)
  degree : Num Γ (fun a => (F a).n)
  width : Num Γ (fun a => (F a).N.coords.tests.length)
  gens : PermList Γ (fun a => (F a).N.gens.map (F a).act)
  basis : Word Γ (fun a => (F a).rows (F a).N.coords.gens)
  actions : Word Γ (fun a => (F a).matrices)

structure Input (Γ : Context α) (X : α → Job) : Prop extends Data Γ (fun a => (X a).toFrame) where
  offsets : Word Γ (fun a => (X a).rows ((X a).N.gens.map (X a).x.f))
  goal : Word Γ (fun a => (X a).row (X a).x.target)

namespace Data

variable {F : α → Frame} (h : Data Γ F)

theorem pull (h : Data Γ F) (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ i y, Δ.val (r i) y = Γ.val i (e y)) :
    Data Δ (fun y => F (e y)) :=
  ⟨h.prime.pull e r hr, h.degree.pull e r hr, h.width.pull e r hr, Word.pull h.gens e r hr,
    h.basis.pull e r hr, h.actions.pull e r hr⟩

theorem reindex (h : Data Γ F) (e : β → α) : Data (Γ.reindex e) (fun y => F (e y)) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (h : Data Γ F) (m : α → ℕ) : Data (Γ.bindFin m) (fun y => F y.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

include h

theorem count : Num Γ (fun a => (F a).N.gens.length) :=
  Atom.Probe.count (l := fun a => (F a).N.gens) (f := fun a => (F a).act) h.gens

theorem span : Num Γ (fun a => (F a).N.coords.gens.length) :=
  Elimination.count (p := fun a => (F a).p) (V := fun a => (F a).N.V)
    (cs := fun a => (F a).N.coords.tests) (xs := fun a => (F a).N.coords.gens) h.basis

theorem dimension : Num Γ (fun a => (F a).N.dimension) :=
  Elimination.rank (p := fun a => (F a).p) (V := fun a => (F a).N.V)
    (fun a => (F a).N.coords.tests) (fun a => (F a).N.coords.gens) h.prime h.width h.basis

end Data

namespace Input

variable {X : α → Job}

theorem pull (h : Input Γ X) (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ i y, Δ.val (r i) y = Γ.val i (e y)) :
    Input Δ (fun y => X (e y)) :=
  ⟨h.toData.pull e r hr, h.offsets.pull e r hr, h.goal.pull e r hr⟩

theorem reindex (h : Input Γ X) (e : β → α) : Input (Γ.reindex e) (fun y => X (e y)) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (h : Input Γ X) (m : α → ℕ) : Input (Γ.bindFin m) (fun y => X y.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

end Input
end GI.RAM.First.Quartic.Inflation.Solvable
