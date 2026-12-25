module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Comparison
public import GIMachine.Quartic.Affine.Nonprincipal.Direct.Read
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Enumeration

@[expose] public section

/-!
# Reading the uncompressed reply of a direct row

The local action search uses the original stabilizer permutations
for both the orbit representatives and the Schreier generators.
The list is kept in order until after the representative is shifted.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra.Transport
open GI.RAM.Quartic

open GI.Quartic GI.FiniteAlgebra

private theorem raw_pack {α : Type} {Γ : Context α} {m : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)] (f : ∀ a, G a →* Perm (m a))
    (l : ∀ a, List (G a)) (t : ∀ a, Option (G a))
    (hl : PermList Γ (fun a => (l a).map (f a)))
    (ht : PermList Γ (fun a => (t a).toList.map (f a))) :
    Word Γ (fun a => Solvable.reply (f a) ((t a).map fun g => ⟨l a,g⟩)) := by
  apply (Word.iteEq ht.count (Num.const Γ 0) (Word.bit Γ false)
    ((Word.bit Γ true).append (Word.append hl ht.data))).congr
  intro a
  dsimp only
  cases t a with
  | none => rfl
  | some g =>
    simp only [Option.toList_some,List.map_cons,List.map_nil,List.length_singleton,
      Nat.one_ne_zero,ite_false,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl

section One

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {x : Job M}
    (w : x.Seed) (i j : w.Index)

theorem row_enumerated (hs : M.action.Simple) (ho : ¬ Principal M.action x.f) :
    letI := w.componentEq i
    GI.Tables.Bounded.representatives (w.localAction i) 0 (w.localGens i) (workScale d) =
      some (w.directRow hs ho i).words := by
  unfold Job.Seed.directRow
  exact (Option.some_get _).symm

end One

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x)

variable (hs : ∀ a, (M a).action.Simple)
    (ho : ∀ a, ¬ Principal (M a).action (x a).f)
    (hw : Num Γ (fun a => workScale (d a)))
variable (i j : ∀ a, (w a).Row) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val))

include h hx hw hi hj

theorem rawRow :
    Word Γ (fun a => Solvable.reply
      ((u a).comp ((w a).labels.stabilizer ((w a).index.symm (i a))).subtype)
      (((w a).directRow (hs a) (ho a) ((w a).index.symm (i a))).raw ((w a).index.symm (j a)))) := by
  let r := fun a => (w a).index.symm (i a)
  let c := fun a => (w a).index.symm (j a)
  let G := fun a => (w a).labels.stabilizer (r a)
  let X := fun a => (w a).system.Component (r a)
  let ρ := fun a => (w a).localAction (r a)
  let f := fun a => (u a).comp (G a).subtype
  let s := fun a => (w a).localGens (r a)
  let L := fun a => ((w a).directRow (hs a) (ho a) (r a)).words
  let v : ∀ a, X a := fun _ => 0
  let t := fun a => (w a).aim (r a) (c a)
  let _ : ∀ a, DecidableEq (X a) := fun a => (w a).componentEq (r a)
  have hg := h.rowLocal i hi
  have z := Nonprincipal.Direct.read (Γ := Γ) (G := fun a => ↥(G a)) (X := X)
    (ρ := ρ) (v := v) (t := t) (f := f) (k := f) s L h.degree h.degree hw hg hg
    (h.rowSourceTest hx i hi) (h.rowTargetTest hx i j hi hj)
    (fun a => row_enumerated (w a) (r a) (hs a) (ho a))
  exact raw_pack f (fun a => Sift.schreierList (ρ a) (v a) (s a) (L a))
    (fun a => (L a).find? (fun g => decide ((ρ a).act (v a) g = t a))) z.1 z.2

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Seed
