module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Align.Route

@[expose] public section

/-!
# Testing the alignment list against the chosen branch
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover


open ShortRead

structure Positioned {α : Type} (Γ : Formula.Context α) (z : α → Route) : Prop where
  surface : Surface Γ (fun i => (z i).b)
  target : Shown Γ (fun i => board (z i).b.x.a)
    (fun i => (z i).b.roll.atRow (z i).j)
  coset : Word Γ (fun i => Pullback.coset (z i).b.x.act (z i).q)
  faithful : ∀ i, Span.Faithful (z i).b.x

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {z : α → Route}

namespace Positioned

variable (h : Positioned Γ z)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) : Positioned Δ (z ∘ e) :=
  ⟨h.surface.pull e k he,h.target.pull e k he,h.coset.pull e k he,fun i => h.faithful (e i)⟩

theorem reindex (e : β → α) : Positioned (Γ.reindex e) (z ∘ e) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (n : α → ℕ) : Positioned (Γ.bindFin n) (z ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem tail : Scan.Table Γ (fun i => (z i).b.x.amb (z i).tail) :=
  (Pullback.parts (fun i => (z i).b.x.act) (fun i => (z i).q)
    h.surface.visible.total h.coset).2

theorem offset (m : ∀ i, (z i).b.M) (hm : Scan.Table Γ (fun i => (z i).b.f (m i))) :
    Scan.Table Γ (fun i => (z i).b.x.amb ((m i).val * (z i).tail)) :=
  Word.congr (hm.mul h.tail h.surface.visible.total) fun i =>
    congrArg (Codec.permutation _).put (map_mul (z i).b.x.amb _ _).symm

variable (op : UnitRAM.Serves)
include op

theorem probe (m : ∀ i, (z i).b.M) (hm : Scan.Table Γ (fun i => (z i).b.f (m i))) :
    Word Γ (fun i => Span.code (z i).b.x ((z i).probe (m i))) :=
  Span.correction h.surface.visible.seen op h.faithful _ _ h.surface.sourceSpan
    (h.surface.targetSpan (fun i => (z i).j) h.target) _ (h.offset m hm)

theorem admitted (m : ∀ i, (z i).b.M) (hm : Scan.Table Γ (fun i => (z i).b.f (m i))) :
    Num Γ (fun i => bit ((z i).accepts (m i) = true)) :=
  Span.present (x := fun i => (z i).b.x) (s := fun i => (z i).probe (m i)) (h.probe op m hm)

theorem scan (l : ∀ i, List (z i).b.M)
    (hl : PermList Γ (fun i => (l i).map (z i).b.f)) :
    Num (Γ.bindFin fun i => (l i).length) (fun v =>
      bit ((z v.1).accepts ((l v.1).get v.2) = true)) := by
  let n := fun i => (l i).length
  have rows := Atom.Probe.entries (l := l) (f := fun i => (z i).b.f) hl h.surface.visible.total
  exact (h.liftFin n).admitted op (fun v => (l v.1).get v.2) rows

set_option maxHeartbeats 850000 in
theorem flags : Num (Γ.bindFin fun i => (z i).b.ys.length) (fun v =>
    bit ((z v.1).accepts ((z v.1).b.ys.get v.2) = true)) := by
  let l : ∀ i, List (z i).b.M := fun i => (z i).b.ys
  have w := h.scan op l h.surface.elements
  exact w

theorem missing : Num Γ (fun i => bit ((z i).aim = none)) := by
  apply (find_none (l := fun i => (z i).b.ys)
    (q := fun i => (z i).accepts) h.surface.count (h.flags op)).congr
  intro i
  exact congrArg bit (propext ((z i).b.absent (z i).j (z i).tail))

end Positioned

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

