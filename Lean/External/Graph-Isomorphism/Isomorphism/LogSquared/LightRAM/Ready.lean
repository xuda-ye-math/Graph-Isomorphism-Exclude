module

public import Isomorphism.LogSquared.LightRAM.Win

@[expose] public section

/-! # Compute the source and target spans and read the exact eligible generators -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed GI.Position.Batches
open Mixed.Cover ShortRead

open GI.RAM.Auxiliary.SingleExponential
variable {aux : Solver} {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {r : α → Branch} {b : α → RowCut} {w : α → Win}

namespace View

variable (h : View aux Γ b)
include h

theorem sourceSpan : Word Γ (fun i => (b i).x.rows (b i).rs) :=
  h.visible.cyclic (fun i => (b i).I) h.shown (fun i => (b i).x.N.x) h.visible.data.source

theorem targetSpan (j : ∀ i, (b i).x.Index)
    (u : Shown Γ (fun i => board (b i).x.x) (fun i => (b i).roll.atRow (j i))) :
    Word Γ (fun i => (b i).x.rows ((b i).ts (j i))) :=
  h.visible.cyclic _ u (fun i => (b i).x.N.y) h.visible.data.target

end View

structure Active (aux : Solver) (Γ : Formula.Context α) (r : α → Branch) : Prop where
  surface : View aux Γ (fun i => (r i).b)
  shown : Shown Γ (fun i => board (r i).b.x.x)
    (fun i => (r i).b.roll.atRow (r i).z.j)
  coset : Word Γ (fun i => Pullback.coset (r i).b.x.act (r i).z.q)
  cap : Num Γ (fun i => (r i).c.cap)
  solve : Physical aux ∧ ∀ i, (r i).c.Uses aux

namespace Active

variable (h : Active aux Γ r)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) : Active aux Δ (r ∘ e) := by
  obtain ⟨hp,chosen⟩ := h.solve
  exact ⟨h.surface.pull e k he,h.shown.pull e k he,h.coset.pull e k he,
    h.cap.pull e k he,hp,fun i => chosen (e i)⟩

theorem reindex (e : β → α) : Active aux (Γ.reindex e) (r ∘ e) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (n : α → ℕ) : Active aux (Γ.bindFin n) (r ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem tail : Scan.Table Γ (fun i => (r i).b.x.amb (r i).z.tail) :=
  (Pullback.parts (fun i => (r i).b.x.act) (fun i => (r i).z.q)
    h.surface.visible.total h.coset).2

theorem display : Display aux Γ (fun i => (r i).c.slice) :=
  ⟨h.surface.visible,fun i => (h.surface.visible.valid i).regular,
    fun i => (h.surface.visible.valid i).faithful,h.surface.shown,h.cap,
    h.surface.sourceSpan,h.surface.targetSpan (fun i => (r i).z.j) h.shown,h.tail⟩

theorem answer : Word Γ (fun i => (r i).c.wire) := by
  obtain ⟨hp,chosen⟩ := h.solve
  exact Prepared.solve (c := fun i => (r i).c) ⟨h.display,chosen⟩ hp

theorem missing : Num Γ (fun i => bit ((r i).aim = none)) :=
  Solvable.absent (fun i => (r i).b.f) (fun i => (r i).aim) h.answer

end Active

abbrev Ready (aux : Solver) (Γ : Formula.Context α) (w : α → Win) := Active aux Γ (fun i => (w i).r)

namespace Ready

variable (h : Ready aux Γ w)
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

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
