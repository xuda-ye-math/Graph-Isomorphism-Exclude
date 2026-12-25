module

public import GIMachine.First.Atom.Pointwise.Points
public import GIMachine.Quartic.Affine.Operators.End
public import GIReduce.Abelian.Types.PairRows

@[expose] public section

/-!
# Rows of the joint operator algebra

A paired row contains the first coordinate probes followed by the
second coordinate probes. All componentwise operations use the two
original affine bases, without constructing a basis of a tensor space.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra GI.Abelian.Types Formula First.Atom.Pointwise

theorem pairedValues {p : ℕ} [Fact p.Prime] {M V : Type}
    [AddCommGroup M] [Module (ZMod p) M] [AddCommGroup V] [Module (ZMod p) V]
    (c : Coordinates (ZMod p) M) (d : Coordinates (ZMod p) V) (x : M × V) :
    values (paired c d).tests x = values c.tests x.1 ++ values d.tests x.2 := by
  simp only [values,paired,List.map_append,List.map_map]
  rfl

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {M V : α → Type}
    [∀ a, AddCommGroup (M a)] [∀ a, Module (ZMod (p a)) (M a)]
    [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    (c : ∀ a, Coordinates (ZMod (p a)) (M a)) (d : ∀ a, Coordinates (ZMod (p a)) (V a))

theorem joinRows (x : ∀ a, M a × V a)
    (hx : Word Γ (fun a => row (c a).tests (x a).1))
    (hy : Word Γ (fun a => row (d a).tests (x a).2)) :
    Word Γ (fun a => row (paired (c a) (d a)).tests (x a)) := by
  apply (concat hx hy).congr
  intro a
  rw [row,pairedValues]

theorem splitRows (x : ∀ a, M a × V a)
    (hn : Num Γ (fun a => (c a).tests.length))
    (h : Word Γ (fun a => row (paired (c a) (d a)).tests (x a))) :
    Word Γ (fun a => row (c a).tests (x a).1) ∧
    Word Γ (fun a => row (d a).tests (x a).2) := by
  obtain ⟨hl,hr⟩ := split_word h hn
  have len (a : α) : (c a).tests.length = (values (c a).tests (x a).1).length :=
    (List.length_map _).symm
  constructor
  · apply hl.congr
    intro a
    rw [pairedValues,len,List.take_left]
    rfl
  · apply hr.congr
    intro a
    rw [pairedValues,len,List.drop_left]
    rfl

end GI.RAM.Quartic.Elimination

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra
open GI.Abelian.Types

variable {α : Type} {Γ : Context α} {p d m n : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M N : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    {v : ∀ a, (N a).G →* Perm (n a)} {y : ∀ a, Job (N a)} (r : Data Γ v y)

include h r

theorem jointWidth : Num Γ (fun a =>
    (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests.length) :=
  (h.endWidth.add r.endWidth).congr fun _ => by
    simp only [paired,List.length_append,List.length_map]

theorem jointOne : Word Γ (fun a => Elimination.row
    (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests 1) :=
  Elimination.joinRows (fun a => (M a).coords.endomorphisms)
    (fun a => (N a).coords.endomorphisms) (fun _ => 1) h.endOne r.endOne

theorem jointMul (T S : ∀ a, Pairs (ZMod (p a)) (M a).V (N a).V)
    (ht : Word Γ (fun a => Elimination.row
      (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests (T a)))
    (hs : Word Γ (fun a => Elimination.row
      (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests (S a))) :
    Word Γ (fun a => Elimination.row
      (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests (T a * S a)) := by
  let c := fun a => (M a).coords.endomorphisms
  let d := fun a => (N a).coords.endomorphisms
  obtain ⟨tl,tr⟩ := Elimination.splitRows c d T h.endWidth ht
  obtain ⟨sl,sr⟩ := Elimination.splitRows c d S h.endWidth hs
  exact Elimination.joinRows c d (fun a => T a*S a)
    (h.endMul (fun a => (T a).1) (fun a => (S a).1) tl sl)
    (r.endMul (fun a => (T a).2) (fun a => (S a).2) tr sr)


end GI.RAM.First.Quartic.Inflation.Affine.Data
