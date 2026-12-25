module

public import GIReduce.Table.Subset.Triple
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Kernel

@[expose] public section

/-!
# Displaying an arbitrary triple of subset coordinates

The group acts on the positions through an arbitrary right action.
Its faithful numbering is used for elements and cosets. Only the
ordered orbits, the cell table and pair intersections are observed.
-/

noncomputable section

namespace GI.RAM.SingleExponential.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset
open Formula First First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
open GI.RAM.ShortRead GI.Position.Batches

structure Mode where
  G : Type
  [group : Group G]
  X : Type
  [finite : Fintype X]
  [eq : DecidableEq X]
  d : Domain X
  ρ : RightAction G X
  width : ℕ
  u : G →* GI.Faithful.Perm width
  faithful : Function.Injective u
  gens : List G
  top : listGroup gens = ⊤
  solve : ∀ q : Pair G, q.Reply
  cells : Cells G (Finset X × Finset X × Finset X)

attribute [instance] Mode.group Mode.finite Mode.eq

abbrev chart (m : Mode) : Board where
  X := m.X
  d := m.d

abbrev Matrix (a : Mode) := Cells a.G (Axis (chart a))
abbrev Cell (a : Mode) := Result a.G

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Mode}

abbrev Returned (Γ : Context α) (a : α → Mode) (r : ∀ i, Cell (a i)) :=
  Word Γ (fun i => Pullback.reply (a i).u (r i))

abbrev VisiblePoint (Γ : Context α) (a : α → Mode) (x : ∀ i, (a i).X) :=
  Num Γ (fun i => ((chart (a i)).rank (x i)).val)

structure Input (Γ : Context α) (a : α → Mode) : Prop where
  count : Num Γ (fun i => (chart (a i)).n)
  width : Num Γ (fun i => (a i).width)
  power : Num Γ (fun i => 2^(chart (a i)).n)
  actual : PermList Γ (fun i => (a i).gens.map (a i).u)
  intersection : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
    (∀ j i, Δ.val (k j) i = Γ.val j (e i)) → ∀ q : ∀ i, Pair (a (e i)).G,
    Word Δ (fun i => Pullback.coset (a (e i)).u (q i).left) →
    Word Δ (fun i => Pullback.coset (a (e i)).u (q i).right) →
    Returned Δ (a ∘ e) (fun i => ((a (e i)).solve (q i)).answer)
  movePoint : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
    (∀ j i, Δ.val (k j) i = Γ.val j (e i)) → ∀ x : ∀ i, (a (e i)).X,
    VisiblePoint Δ (a ∘ e) x → ∀ g : ∀ i, (a (e i)).G,
    Scan.Table Δ (fun i => (a (e i)).u (g i)) →
    VisiblePoint Δ (a ∘ e) (fun i => (a (e i)).ρ.act (x i) (g i))

structure Display (Γ : Context α) (a : α → Mode) : Prop extends Input Γ a where
  entries : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
    (∀ j i, Δ.val (k j) i = Γ.val j (e i)) →
    ∀ I J P Q R S : ∀ i, Finset (a (e i)).X,
    Shown Δ (chart ∘ (a ∘ e)) I → Shown Δ (chart ∘ (a ∘ e)) J →
    Shown Δ (chart ∘ (a ∘ e)) P → Shown Δ (chart ∘ (a ∘ e)) Q →
    Shown Δ (chart ∘ (a ∘ e)) R → Shown Δ (chart ∘ (a ∘ e)) S →
    Returned Δ (a ∘ e) (fun i => (a (e i)).cells (I i,P i,R i) (J i,Q i,S i))

abbrev Mode.reply (a : Mode) :=
  Pullback.reply a.u (((tripleSolver a.ρ a.d a.gens a.top).run a.cells).run a.solve)

end GI.RAM.SingleExponential.Subset
