module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Process.Grid
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Range

@[expose] public section

/-!
# One pass through the issued row and column questions
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

open Formula Image GI.Faithful GI.RAM.ShortRead
open GI.Position GI.Position.Batches.Mixed GI.Primitive Module

open Archive

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Task} {mail : Task → Bits}

def Readable (Γ : Context α) (x : α → Task) :=
  ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
  (∀ a i, Δ.val (k a) i = Γ.val a (e i)) →
  ∀ i j : ∀ b, (x (e b)).Index,
    Num Δ (fun b => (i b).val) → Num Δ (fun b => (j b).val) →
      Word Δ (fun b => Pullback.reply (x (e b)).act ((x (e b)).cells (i b) (j b)))

structure Entries (Γ : Context α) (x : α → Task) (mail : Task → Bits) : Prop where
  count : Num Γ (fun i => (x i).C.p.points.length)
  entry : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
    (∀ a i, Δ.val (k a) i = Γ.val a (e i)) →
    ∀ i j : ∀ b, (x (e b)).Index,
      Num Δ (fun b => (i b).val) → Num Δ (fun b => (j b).val) →
      Records Δ mail (fun b => (x (e b)).calls (i b) (j b)) ∧
      (Records Δ Task.reply (fun b => (x (e b)).calls (i b) (j b)) →
        Word Δ (fun b => Pullback.reply (x (e b)).act
          (((x (e b)).entries (i b) (j b)).run ((x (e b)).rowService (i b)))))

namespace Entries

variable (h : Entries Γ x mail)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ a i, Δ.val (k a) i = Γ.val a (e i)) :
    Entries Δ (fun i => x (e i)) mail where
  count := h.count.pull e k he
  entry f j hf := h.entry (e ∘ f) (j ∘ k) (fun a i => (hf _ _).trans (he a (f i)))

theorem liftFin (n : α → ℕ) : Entries (Γ.bindFin n) (fun z => x z.1) mail :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem columns (i : ∀ b, (x b).Index) (hi : Num Γ (fun b => (i b).val)) :
    Records (Γ.bindFin (fun b => (x b).C.p.points.length)) mail
      (fun z => (x z.1).calls (i z.1) z.2) :=
  (h.entry (Δ := Γ.bindFin (fun b => (x b).C.p.points.length)) Sigma.fst some
    (fun _ _ => rfl) (fun z => i z.1) Sigma.snd (hi.liftFin _) (Num.finIndex _ _)).1

theorem row (i : ∀ b, (x b).Index) (hi : Num Γ (fun b => (i b).val)) :
    Records Γ mail (fun b => (x b).rowCalls (i b)) :=
  combine (fun b => (x b).calls (i b)) (h.columns i hi) h.count

theorem rows : Records (Γ.bindFin (fun b => (x b).C.p.points.length)) mail
    (fun z => (x z.1).rowCalls z.2) :=
  (h.liftFin (fun b => (x b).C.p.points.length)).row (fun z => z.2)
    (Num.finIndex Γ (fun b => (x b).C.p.points.length))

theorem outgoing : Records Γ mail (fun b => (x b).children) :=
  (combine (fun b => (x b).rowCalls) h.rows h.count).congr fun i => (x i).grid_calls.symm

end Entries
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

