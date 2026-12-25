module

public import GIReduce.Bound.Ordinary.Table.Local.Substitute
public import GIMachine.First.Atom.Lift.Result
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import Isomorphism.First.Alternative.Short.Read.Result

@[expose] public section

/-!
# The two images needed by a local table conversion

A split is visible when the two degrees and the two images of the
numbered generating list are visible. The original degree and source
generators can be recovered from every actual short question.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.TableLocal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]

structure Given (Γ : Context α) (R : ∀ i, Numbered (d i) (s i) (G i))
    (S : ∀ i, Split (R i)) : Prop where
  topSize : Num Γ (fun i => (S i).b)
  localSize : Num Γ (fun i => (S i).t)
  top : PermList Γ (fun i => (R i).gens.map (S i).top)
  small : PermList Γ (fun i => (R i).gens.map (S i).localAction)

structure Visible (Γ : Context α) (R : ∀ i, Numbered (d i) (s i) (G i))
    (S : ∀ i, Split (R i)) (w : ∀ i, Tables.Question (d i) (G i))
    : Prop extends Given Γ R S where
  source : Word Γ (fun i => (Table.request (R i) (w i)).encode)

variable {R : ∀ i, Numbered (d i) (s i) (G i)} {S : ∀ i, Split (R i)}
    {w : ∀ i, Tables.Question (d i) (G i)}

theorem Given.pull (h : Given Γ R S) {β : Type} {Δ : Context β}
    (e : β → α) (r : Γ.Key → Δ.Key) (he : ∀ j b, Δ.val (r j) b = Γ.val j (e b)) :
    Given Δ (fun b => R (e b)) (fun b => S (e b)) :=
  ⟨h.topSize.pull e r he,h.localSize.pull e r he,h.top.pull e r he,h.small.pull e r he⟩

namespace Visible

variable (h : Visible Γ R S w)

include h

theorem pull {β : Type} {Δ : Context β}
    (e : β → α) (r : Γ.Key → Δ.Key) (he : ∀ j b, Δ.val (r j) b = Γ.val j (e b)) :
    Visible Δ (fun b => R (e b)) (fun b => S (e b)) (fun b => w (e b)) :=
  ⟨h.toGiven.pull e r he,h.source.pull e r he⟩

theorem liftFin (k : α → ℕ) :
    Visible (Γ.bindFin k) (fun z => R z.1) (fun z => S z.1) (fun z => w z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem first :
    ShortRead.Packet Γ (fun i => (Table.request (R i) (w i)).topQuestion.packet) :=
  (ShortRead.parseShort (r := fun i => Table.request (R i) (w i)) h.source).1

theorem second :
    ShortRead.Packet Γ (fun i => (Table.request (R i) (w i)).localPacket) :=
  (ShortRead.parseShort (r := fun i => Table.request (R i) (w i)) h.source).2

theorem blocks : Num Γ (fun i => (w i).problem.q) := h.first.blocks
theorem degree : Num Γ s := h.first.degree
theorem auxiliary : Num Γ (fun i => (w i).extra.degree) := h.second.degree

theorem gens : PermList Γ (fun i => (R i).gens.map (R i).action) := by
  apply Word.congr h.first.gens
  intro i
  change (Codec.permutation _).list.put
    (((R i).gens.map (R i).action.rangeRestrict).map (R i).action.range.subtype) = _
  rw [List.map_map]
  rfl

theorem extra : PermList Γ (fun i => (w i).extra.gens.map (w i).extra.group.subtype) :=
  h.second.gens

theorem transfer {m : α → ℕ} (f : ∀ i, G i →* Perm (m i)) (hm : Num Γ m)
    (hf : PermList Γ (fun i => (R i).gens.map (f i)))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (R i).action (g i))) :
    Scan.Table Γ (fun i => f i (g i)) := by
  have p := Atom.Lift.transfer (fun i => (R i).action) f (fun i => (R i).injective)
    (fun i => (R i).gens) (fun i => [g i]) (fun i => (R i).generated)
    h.degree hm h.gens hf ((Num.const Γ 1).put.append (Word.append hg (Word.const Γ [])))
  exact p.get hm (i := fun _ => ⟨0,Nat.lt_succ_self 0⟩) (Num.const Γ 0)

end Visible

end GI.Quartic.OrdinaryRAM.TableLocal
