module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Local
public import Isomorphism.First.Quartic.Ordinary.RowMarked.Split
public import Isomorphism.First.Quartic.Ordinary.RowRecover.Restore

@[expose] public section

/-!
# Using the short port for focused comparisons

The frame and its actual answers are fixed throughout one comparison.
Every table call receives the same header. A split acts on the
outgoing questions only, so a returned answer is still numbered
by the original group of the table.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.RowFocus

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

structure Port (r : Tables.Rates) where
  d : ℕ
  j : Internal d
  F : Frame j
  c : Rules
  T : Tables.Reduction r d
  f : ∀ q : F.Request c, q.val.Reply
  header : Bits

variable {r : Tables.Rates}

namespace Port

variable (x : Port r)

abbrev Task := x.F.Request x.c
abbrev Program (A : Type) := Query (fun q : x.Task => q.val.Reply) A
abbrev io (q : x.Task) := (x.header ++ q.val.encode,q.val.wireReply (x.f q))
abbrev log {A : Type} (p : x.Program A) := (p.requests x.f).map x.io
abbrev output {A : Type} (p : x.Program A) := p.run x.f

theorem log_bind {A B : Type} (p : x.Program A) (q : A → x.Program B) :
    x.log (p.bind q) = x.log p ++ x.log (q (x.output p)) := by
  rw [log,Query.requests_bind,List.map_append]

variable {G : Type} [Group G] {s : ℕ} (R : Numbered x.d s G)
    (S : Table.Local.Split R) (t : Tables.Input G) (h : Table.Local.Limits x.F x.c r S t)

def call : TableRAM.Call where
  d := x.d
  s := s
  G := G
  R := R
  t := t
  r := r
  T := x.T
  j := x.j
  F := x.F
  c := x.c
  mode := .split S
  support := h
  f := x.f
  header := x.header

theorem call_valid (ok : ∀ q : x.Task, q.val.Good (x.f q)) : (x.call R S t h).valid :=
  fun q _ => ok q

end Port

variable {α : Type} {Γ : Formula.Context α} {x : α → Port r}

/-- The only operation requested from the table routine by the
focused solver. Context extension allows arbitrary bounded indices. -/
def TablesAt (Γ : Formula.Context α) (x : α → Port r) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ {G : β → Type} [∀ b, Group (G b)] {s : β → ℕ}
      (R : ∀ b, Numbered (x (e b)).d (s b) (G b)) (S : ∀ b, Table.Local.Split (R b))
      (t : ∀ b, Tables.Input (G b))
      (h : ∀ b, Table.Local.Limits (x (e b)).F (x (e b)).c r (S b) (t b)),
      TableLocal.Given Δ R S → Word Δ (fun b => ((t b).packet (R b)).encode) →
      Plays Δ (fun b => (x (e b)).log (Table.Local.run (x (e b)).T (h b)))
        (fun b => QuarticJoined.reply (R b)
          ((x (e b)).output (Table.Local.run (x (e b)).T (h b))))

namespace TablesAt

theorem pull (H : TablesAt Γ x) {β : Type} {Δ : Formula.Context β}
    (e : β → α) (v : Γ.Key → Δ.Key) (he : ∀ j b, Δ.val (v j) b = Γ.val j (e b)) :
    TablesAt Δ (fun b => x (e b)) := by
  intro γ Θ f sub
  exact H (e ∘ f) ⟨sub.port ∘ v,fun j b => (sub.value _ b).trans (he j (f b))⟩

theorem reindex (H : TablesAt Γ x) {β : Type} (e : β → α) :
    TablesAt (Γ.reindex e) (fun b => x (e b)) :=
  H.pull e id (fun _ _ => rfl)

theorem apply (H : TablesAt Γ x) {G : α → Type} [∀ i, Group (G i)] {s : α → ℕ}
    (R : ∀ i, Numbered (x i).d (s i) (G i)) (S : ∀ i, Table.Local.Split (R i))
    (t : ∀ i, Tables.Input (G i))
    (h : ∀ i, Table.Local.Limits (x i).F (x i).c r (S i) (t i))
    (hs : TableLocal.Given Γ R S) (hw : Word Γ (fun i => ((t i).packet (R i)).encode)) :
    Plays Γ (fun i => (x i).log (Table.Local.run (x i).T (h i)))
      (fun i => QuarticJoined.reply (R i) ((x i).output (Table.Local.run (x i).T (h i)))) :=
  H id ⟨id,fun _ _ => rfl⟩ R S t h hs hw

end TablesAt

end GI.Quartic.OrdinaryRAM.Regular.RowFocus

