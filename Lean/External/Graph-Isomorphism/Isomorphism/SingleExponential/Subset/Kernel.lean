module

public import Isomorphism.SingleExponential.Subset.Mode

@[expose] public section

/-!
# Reading and replaying one coordinate of a subset table
-/

noncomputable section

namespace GI.RAM.SingleExponential.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset
open Formula First First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
open GI.RAM.ShortRead GI.Position.Batches

abbrev ρ (a : Mode) := a.ρ

def fields (a : Mode) (c : Matrix a) : Data (chart a) :=
  fun I J => Pullback.reply a.u (c I J)

abbrev pulse (a : Mode) := pass a.ρ a.d a.gens a.solve
abbrev rounds (a : Mode) := 2 ^ Nat.clog 2 a.d.points.length

theorem precise (a : Mode) (c : Matrix a) :
    ((subsets a.ρ a.d a.gens a.top).run c).run a.solve =
      ((pulse a)^[rounds a] c) ∅ ∅ :=
  replay a.ρ a.d a.gens a.solve _ c

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Mode}

abbrev Available (Γ : Context α) (a : α → Mode) (c : ∀ i, Matrix (a i)) :=
  Read Γ (chart ∘ a) (fun i => fields (a i) (c i))

namespace Input

variable (h : Input Γ a)

include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (r j) i = Γ.val j (e i)) :
    Input Δ (a ∘ e) where
  count := h.count.pull e r he
  width := h.width.pull e r he
  power := h.power.pull e r he
  actual := h.actual.pull e r he
  intersection f k hf := h.intersection (e ∘ f) (k ∘ r)
    (fun j i => (hf (r j) i).trans (he j (f i)))
  movePoint f k hf := h.movePoint (e ∘ f) (k ∘ r)
    (fun j i => (hf (r j) i).trans (he j (f i)))

theorem reindex (e : β → α) : Input (Γ.reindex e) (a ∘ e) :=
  h.pull e id (fun _ _ => rfl)

theorem full : Full Γ (chart ∘ a) :=
  ⟨First.Quartic.Inflation.Affine.Mixed.Cover.enumerate (A := chart ∘ a) h.count h.power⟩

theorem roots : Returned Γ a (fun i => whole (a i).gens) := by
  apply ((Word.bit Γ true).append (Word.append h.actual
    (Scan.Table.identity h.width))).congr
  intro i
  simp only [whole,Pullback.reply,Option.map_some,Codec.option,GI.Faithful.Payload.cosetCodec,
    Codec.pair,Codec.via,GeneratorCoset.project,map_one,List.cons_append,List.nil_append]

end Input

end GI.RAM.SingleExponential.Subset
