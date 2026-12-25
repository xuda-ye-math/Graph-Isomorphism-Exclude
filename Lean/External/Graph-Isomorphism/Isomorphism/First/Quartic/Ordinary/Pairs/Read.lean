module

public import Isomorphism.First.Quartic.Ordinary.Pairs.Reply
public import Isomorphism.First.Alternative.Short.Diagonal.Columns

@[expose] public section

/-!
# Reading an ordinary quotient reply

The auxiliary action occupies the second block of the supplied
permutation. The first block suffices to remove that action. Exact
truncation for a valid reply permits compression of the entire list.
-/

namespace GI.Quartic.Large.Linear.Engine.Pairs

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Faithful GI.RAM.ShortRead
open GI.Tables GI.RAM.QuarticProjection

theorem project {G H : Type} [Group G] [Group H] {n : ℕ} (u : H →* Perm n)
    (f : G →* H) (r : Option (GeneratorCoset G)) :
    Pullback.reply (u.comp f) r = Pullback.reply u (r.map (GeneratorCoset.project f)) := by
  cases r with
  | none => rfl
  | some p =>
    simp only [Pullback.reply,Option.map_some,GeneratorCoset.project,List.map_map]
    rfl

variable {α : Type} {Γ : Context α} {x : α → Sample} {B : ∀ i, (x i).Slice}

theorem top {d : α → ℕ} (t : ∀ i, TopQuestion (d i))
    (hq : Num Γ (fun i => (t i).q)) (hs : Num Γ (fun i => (t i).J.degree))
    (r : ∀ i, (t i).pureTop.Reply)
    (hr : Word Γ (fun i => (t i).pureTop.wireReply (r i)))
    (good : ∀ i, (t i).pureTop.Good (r i)) :
    Word Γ (fun i => Second.answer (t i) ((t i).read (r i))) := by
  let a := fun i => (t i).pureTop
  let u := fun i => (a i).onSource
  let v := fun i => (t i).faithful
  let w := fun i => (v i).comp (t i).remove
  have h : Shape Γ a := ⟨hq,hs,Num.const Γ 0⟩
  have plain := transport u w r h.degree (fun {β Δ} e inc g hg => by
    have shape : Shape Δ (fun b => a (e b)) :=
      ⟨h.blocks.weaken inc,h.top.weaken inc,h.small.weaken inc⟩
    exact shape.first_column (g := g) hg) hr
  let z := fun i => (r i).map (GeneratorCoset.project (t i).remove)
  have raw : Word Γ (fun i => Pullback.reply (v i) (z i)) :=
    plain.congr (fun i => project (v i) (t i).remove (r i))
  have compact := Cyclic.shorten v (fun i => (t i).faithful_injective)
    (fun i => Fibers.member (t i).display) (fun i => Fibers.member_spec (t i).display)
    z h.topDegree raw
  apply compact.congr
  intro i
  dsimp only [TopQuestion.read]
  rw [(t i).truncate_exact _ (good i)]
  rfl

theorem readTop (hx : Given Γ x phase) (_hb : At Γ x B)
    (h : ∀ i, (x i).j.cover.denominator ≤ (B i).group)
    (r : ∀ i, ((x i).t.segment (B i) (h i)).pureTop.Reply)
    (hr : Word Γ (fun i => ((x i).t.segment (B i) (h i)).pureTop.wireReply (r i)))
    (good : ∀ i, ((x i).t.segment (B i) (h i)).pureTop.Good (r i)) :
    AtReply Γ x (fun i => ((x i).t.segment (B i) (h i)).read (r i)) := by
  let t := fun i => (x i).t.segment (B i) (h i)
  exact (reply x (fun i => (t i).read (r i)) hx.n).mpr
    (top (d := fun i => (x i).d) t (Num.const Γ 1) hx.n r hr good)

end GI.Quartic.Large.Linear.Engine.Pairs
