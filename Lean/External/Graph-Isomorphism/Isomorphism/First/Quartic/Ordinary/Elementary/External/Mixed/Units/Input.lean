module

public import GIMachine.Quartic.Affine.Nonunit.Visible
public import GIReduce.Algebra.Finite.UnitTest

@[expose] public section

/-!
# The exact two-copy unit test over a displayed prime algebra
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module

/-- This is the unit test before adjoining the inverse and converting
back from the opposite coefficient algebra. -/
structure Job where
  p : ℕ
  [prime : Fact p.Prime]
  A : Type
  [ring : Ring A]
  [algebra : Algebra (ZMod p) A]
  V : Type
  [group : AddCommGroup V]
  [space : Module (ZMod p) V]
  m : ℕ
  n : ℕ
  a : Basis (Fin m) (ZMod p) A
  b : Basis (Fin n) (ZMod p) V
  ρ : A →ₐ[ZMod p] End (ZMod p) V
  rs : List V
  ts : List V

namespace Job

attribute [instance] prime ring algebra group space

variable (x : Job)

abbrev c := Coordinates.fromBasis x.b
abbrev d := Coordinates.fromBasis x.a
abbrev scalar (u : x.A) := Elimination.row x.d.tests u
abbrev row (v : x.V) := Elimination.row x.c.tests v
abbrev rows (vs : List x.V) := Elimination.rows x.c.tests vs
abbrev run := TwoCopies.unitTest x.a x.ρ x.c x.rs x.ts (Basis.singleton (Fin 1) (ZMod x.p))
abbrev reply := Elimination.result x.d.tests x.run

end Job

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

structure Input (Γ : Context α) (x : α → Job) : Prop where
  algebra : Nonunit.Visible Γ (fun i => (x i).a)
  width : Num Γ (fun i => (x i).n)
  source : Word Γ (fun i => (x i).rows (x i).rs)
  target : Word Γ (fun i => (x i).rows (x i).ts)
  applyAt : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
    (∀ j i, Δ.val (k j) i = Γ.val j (e i)) →
    ∀ (u : ∀ i, (x (e i)).A) (v : ∀ i, (x (e i)).V),
      Word Δ (fun i => (x (e i)).scalar (u i)) → Word Δ (fun i => (x (e i)).row (v i)) →
      Word Δ (fun i => (x (e i)).row ((x (e i)).ρ (u i) (v i)))

namespace Input

variable (h : Input Γ x)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) : Input Δ (x ∘ e) :=
  ⟨h.algebra.weaken (e := e) ⟨k,he⟩,h.width.pull e k he,h.source.pull e k he,h.target.pull e k he,
    fun f r hf => h.applyAt (e ∘ f) (r ∘ k) (fun j i => (hf _ _).trans (he j (f i)))⟩

theorem reindex (e : β → α) : Input (Γ.reindex e) (x ∘ e) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (l : α → ℕ) : Input (Γ.bindFin l) (x ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem act (u : ∀ i, (x i).A) (v : ∀ i, (x i).V)
    (hu : Word Γ (fun i => (x i).scalar (u i))) (hv : Word Γ (fun i => (x i).row (v i))) :
    Word Γ (fun i => (x i).row ((x i).ρ (u i) (v i))) :=
  h.applyAt id id (fun _ _ => rfl) u v hu hv

end Input

def Serves : Prop :=
  ∀ {α : Type} {Γ : Context α} {x : α → Job}, Input Γ x →
    Word Γ (fun i => (x i).reply)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

