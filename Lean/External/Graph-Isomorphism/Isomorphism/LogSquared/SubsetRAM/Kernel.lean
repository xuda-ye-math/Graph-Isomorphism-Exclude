module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Replay
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Loop
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Targets
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Calls

@[expose] public section

/-! # Subset matching on a visible action, with the original faithful numbering

The subset domain can be smaller than the set of positions in the faithful action.
Its movement and intersections are supplied by uniform formulas on that action.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SubsetPlay

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset
open Formula Image Mixed.Cover GI.RAM.ShortRead GI.Position.Batches
open Mixed.Outer (Axis Data Read Full loop pass replay)

structure Task where
  G : Type
  [grp : Group G]
  domain : Board
  action : RightAction G domain.X
  width : ℕ
  act : G →* GI.Faithful.Perm width
  faithful : Function.Injective act
  gens : List G
  top : listGroup gens = ⊤
  intersection : ∀ q : Coupling.Pair G, q.Reply

attribute [instance] Task.grp

abbrev deck := Task.domain
abbrev ρ := Task.action
abbrev Matrix (t : Task) := Cells t.G (Axis (deck t))
abbrev Cell (t : Task) := Result t.G

def fields (t : Task) (c : Matrix t) : Outer.Data (deck t) :=
  fun I J => Pullback.reply t.act (c I J)

abbrev pulse (t : Task) := pass (ρ t) (deck t).d t.gens t.intersection
abbrev rounds (t : Task) := 2 ^ Nat.clog 2 (deck t).d.points.length

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

abbrev VisiblePoint (Γ : Context α) (a : α → Task) (x : ∀ i, (deck (a i)).X) :=
  Num Γ (fun i => ((deck (a i)).rank (x i)).val)

abbrev Available (Γ : Context α) (a : α → Task) (c : ∀ i, Matrix (a i)) :=
  Read Γ (deck ∘ a) (fun i => fields (a i) (c i))

abbrev Returned (Γ : Context α) (a : α → Task) (r : ∀ i, Cell (a i)) :=
  Word Γ (fun i => Pullback.reply (a i).act (r i))

structure Input (Γ : Context α) (a : α → Task) : Prop where
  count : Num Γ (fun i => (deck (a i)).n)
  width : Num Γ (fun i => (a i).width)
  power : Num Γ (fun i => 2^(deck (a i)).n)
  actual : PermList Γ (fun i => (a i).gens.map (a i).act)
  motion : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x : ∀ i, (deck (a (e i))).X, VisiblePoint Δ (a ∘ e) x →
    ∀ g : ∀ i, (a (e i)).G, Scan.Table Δ (fun i => (a (e i)).act (g i)) →
      VisiblePoint Δ (a ∘ e) (fun i => (ρ (a (e i))).act (x i) (g i))
  meetPair : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ q : ∀ i, Coupling.Pair (a (e i)).G,
      Word Δ (fun i => Pullback.coset (a (e i)).act (q i).left) →
      Word Δ (fun i => Pullback.coset (a (e i)).act (q i).right) →
      Word Δ (fun i => Pullback.reply (a (e i)).act ((a (e i)).intersection (q i)).answer)

namespace Input
variable (h : Input Γ a)
include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (r j) i = Γ.val j (e i)) :
    Input Δ (a ∘ e) where
  count := h.count.pull e r he
  width := h.width.pull e r he
  power := h.power.pull e r he
  actual := Word.pull h.actual e r he
  motion {_} {_} {f} inc := h.motion (e := e ∘ f)
    ⟨inc.port ∘ r,fun j i => (inc.value (r j) i).trans (he j (f i))⟩
  meetPair {_} {_} {f} inc := h.meetPair (e := e ∘ f)
    ⟨inc.port ∘ r,fun j i => (inc.value (r j) i).trans (he j (f i))⟩

theorem reindex (e : β → α) : Input (Γ.reindex e) (a ∘ e) :=
  h.pull e id (fun _ _ => rfl)

theorem full : Full Γ (deck ∘ a) :=
  ⟨Mixed.Cover.enumerate (A := deck ∘ a) h.count h.power⟩

theorem roots : Returned Γ a (fun i => whole (a i).gens) := by
  apply ((Word.bit Γ true).append (Word.append h.actual
    (Scan.Table.identity h.width))).congr
  intro i
  simp only [whole,Pullback.reply,Option.map_some,Codec.option,GI.Faithful.Payload.cosetCodec,
    Codec.pair,Codec.via,GeneratorCoset.project,map_one,List.cons_append,List.nil_append]

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SubsetPlay
