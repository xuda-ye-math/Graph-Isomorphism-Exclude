module

public import Isomorphism.SingleExponential.Auxiliary.Branches

@[expose] public section

/-!
# Alignment data on each successful branch

An active branch contains the displayed coupling coset. No ambient
group-order bound is required. On success the generator list in the
compressed span reply has exactly the order of the input to the
three-coordinate test.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed GI.Position.Batches
open Cover ShortRead

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {r : α → Branch} {b : α → Cut.Batch} {w : α → Win}

namespace View

variable (h : View Γ b)
include h

theorem sourceSpan : Word Γ (fun i => (b i).x.rows (b i).rs) :=
  Span.cyclic h.visible (fun i => (b i).I) h.shown (fun i => (b i).x.N.x) h.visible.seen.source

theorem targetSpan (j : ∀ i, (b i).x.I)
    (u : Shown Γ (fun i => board (b i).x.a) (fun i => (b i).roll.atRow (j i))) :
    Word Γ (fun i => (b i).x.rows ((b i).ts (j i))) :=
  Span.cyclic h.visible _ u (fun i => (b i).x.N.y) h.visible.seen.target

end View

structure Active (Γ : Formula.Context α) (r : α → Branch) : Prop where
  surface : View Γ (fun i => (r i).b)
  shown : Shown Γ (fun i => board (r i).b.x.a)
    (fun i => (r i).b.roll.atRow (r i).z.j)
  coset : Word Γ (fun i => Pullback.coset (r i).b.x.act (r i).z.q)
  cap : Num Γ (fun i => (r i).c.cap)
  solve : ∃ aux : Solver, Physical aux ∧ ∀ i, (r i).c.Uses aux

namespace Active

variable (h : Active Γ r)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) : Active Δ (r ∘ e) := by
  obtain ⟨aux,hp,chosen⟩ := h.solve
  exact ⟨h.surface.pull e k he,h.shown.pull e k he,h.coset.pull e k he,
    h.cap.pull e k he,aux,hp,fun i => chosen (e i)⟩

theorem reindex (e : β → α) : Active (Γ.reindex e) (r ∘ e) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (n : α → ℕ) : Active (Γ.bindFin n) (r ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem tail : Scan.Table Γ (fun i => (r i).b.x.amb (r i).z.tail) :=
  (Pullback.parts (fun i => (r i).b.x.act) (fun i => (r i).z.q)
    h.surface.visible.total h.coset).2

theorem display : Display Γ (fun i => (r i).c.slice) :=
  ⟨h.surface.visible,h.surface.regular,h.surface.faithful,h.surface.shown,h.cap,
    h.surface.sourceSpan,h.surface.targetSpan (fun i => (r i).z.j) h.shown,h.tail⟩

theorem answer : Word Γ (fun i => (r i).c.wire) := by
  obtain ⟨aux,hp,chosen⟩ := h.solve
  exact Prepared.answer (c := fun i => (r i).c) ⟨h.display,chosen⟩ hp

theorem missing : Num Γ (fun i => bit ((r i).aim = none)) :=
  Solvable.absent (fun i => (r i).b.f) (fun i => (r i).aim) h.answer

end Active

abbrev Ready (Γ : Formula.Context α) (w : α → Win) := Active Γ (fun i => (w i).r)

namespace Ready

variable (h : Ready Γ w)
include h

theorem parts : PermList Γ (fun i => (w i).a.generators.map (w i).b.f) ∧
    Scan.Table Γ (fun i => (w i).b.f (w i).m) := by
  have hw := h.answer
  have hm : Word Γ (fun i => Solvable.reply (w i).b.f (some (w i).a)) :=
    hw.congr fun i => congrArg (Solvable.reply (w i).b.f) (w i).hit
  exact Solvable.parts (fun i => (w i).b.f) (fun i => some (w i).a) h.surface.visible.total hm

theorem eligible : PermList Γ (fun i => (w i).gs.map (w i).b.perm) :=
  Word.congr (parts h).1 fun i => congrArg (Codec.permutation _).list.put (w i).generators.symm

theorem chosen : Scan.Table Γ (fun i => (w i).b.f (w i).m) := (parts h).2

theorem translation : Scan.Table Γ (fun i => (w i).b.x.amb (w i).offset) :=
  Word.congr ((chosen h).mul h.tail h.surface.visible.total) fun i =>
    congrArg (Codec.permutation _).put (map_mul (w i).b.x.amb _ _).symm

theorem unit : Word Γ (fun i => Span.scalar (w i).b.x (Span.value (w i).b.x (w i).unit)) := by
  have y := Span.correction h.surface.visible.seen UnitRAM.serves h.surface.faithful _ _
    h.display.source h.display.target _ (translation h)
  exact Span.strip (x := fun i => (w i).b.x) y (fun i => (w i).unit) (fun i => (w i).unit_test)

theorem target : Word Γ (fun i => (w i).b.x.row (w i).target.val) :=
  Span.target h.surface.visible.seen (fun i => (w i).offset) (fun i => (w i).unit)
    (translation h) (unit h) (fun i => (w i).target.val) (fun i => (w i).moves)

end Ready
end GI.RAM.Auxiliary.SingleExponential.Mixed
