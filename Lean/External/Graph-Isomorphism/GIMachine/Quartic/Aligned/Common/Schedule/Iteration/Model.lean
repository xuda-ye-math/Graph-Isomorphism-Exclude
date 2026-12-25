module

public import GIMachine.First.Atom.View
public import GIMachine.Quartic.Aligned.Common.Fields
public import GIReduce.Bound.Height.Compute

@[expose] public section

/-!
# Ordered tracks for the physical height computation

The action supplies a faithful numbering with a specified point order.
Every visible column records the actual ordered list at that level,
including all the preimages of the denominator. No table of the
quotient is part of the runtime representation.
-/

noncomputable section

namespace GI.RAM.Quartic.Aligned.Common.Schedule.Iteration

open Formula First First.Image GI.Faithful GI.Height.Compute GI.Vector.Affine.Search

structure Task where
  v : Atom.View
  H : Type
  [group : Group H]
  [finite : Finite H]
  π : v.G →* H
  onto : Function.Surjective π
  s : List v.G
  hs : listGroup s = ⊤
  k : List v.G
  hk : listGroup k = π.ker

attribute [instance] Task.group Task.finite

namespace Task

variable (x : Task)

def K : Node x.v.G (Fintype.card x.v.X) :=
  ⟨x.π.ker,inferInstance,x.v.D.reduce x.k,(x.v.D.reduce_eq _).trans x.hk,x.v.D.reduce_bound _⟩

def R := GI.Height.Compute.compute x.v.D x.s x.hs x.π x.onto x.k x.hk

abbrev Stage (j : ℕ) := Track x.π (Fintype.card x.v.X) j

def columns {j : ℕ} (r : x.Stage j) :=
  Common.fields (List.ofFn fun i : Fin (j+1) =>
    (Codec.permutation x.v.n).list.put ((r.entry i.val).gens.map x.v.act))

end Task

def Advances : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Task) (j : α → ℕ) (r : ∀ a, (x a).Stage (j a)),
    Num Γ (fun a => (x a).v.n) →
    PermList Γ (fun a => (x a).k.map (x a).v.act) →
    Num Γ j → Word Γ (fun a => (x a).columns (r a)) →
    Word Γ (fun a => (x a).columns ((r a).advance pricer (x a).v.D (x a).onto (x a).K rfl))

theorem atColumn {α : Type} {Γ : Context α} (x : α → Task) (j : α → ℕ)
    (r : ∀ a, (x a).Stage (j a)) (h : Word Γ (fun a => (x a).columns (r a)))
    (i : α → ℕ) (hi : Num Γ i) (hi' : ∀ a, i a ≤ j a) :
    PermList Γ (fun a => ((r a).entry (i a)).gens.map (x a).v.act) := by
  let l := fun a => List.ofFn fun t : Fin (j a + 1) =>
    (Codec.permutation (x a).v.n).list.put (((r a).entry t.val).gens.map (x a).v.act)
  have hb : ∀ a, i a < (l a).length := by
    intro a
    rw [show l a = _ from rfl,List.length_ofFn]
    exact Nat.lt_succ_of_le (hi' a)
  apply (Fields.indexed (l := l) h hi hb).congr
  intro a
  simp only [l,List.getElem_ofFn]

end GI.RAM.Quartic.Aligned.Common.Schedule.Iteration
