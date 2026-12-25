module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Joint
public import GIMachine.Quartic.Affine.Inspect.Adjoin

@[expose] public section

/-!
# Closing the simultaneous operator rows under multiplication

The same generator word acts on the entry space and its leaf. Echelon
reduction is performed on the concatenated row so linear dependence
is tested in the product, preserving the joint algebra.
-/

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

theorem jointCross (xs ys : ∀ a, List (Pairs (ZMod (p a)) (M a).V (N a).V))
    (hx : Word Γ (fun a => Elimination.rows (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests (xs a)))
    (hy : Word Γ (fun a => Elimination.rows (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests (ys a))) :
    Word Γ (fun a => Elimination.rows (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests
      ((xs a ×ˢ ys a).map fun z => z.1 * z.2)) := by
  let l := fun i => (xs i).length
  let rightLength := fun i => (ys i).length
  let Δ := Γ.bindFin l
  let n := fun z : Σ i, Fin (l i) => rightLength z.1
  let T := fun z : Σ i, Fin (l i) => (xs z.1).get z.2
  let S := fun z : Σ b, Fin (n b) => (ys z.1.1).get z.2
  have left := (Elimination.all_rows (h.jointWidth r) hx).liftFin n
  have right := Elimination.all_rows (Γ := Δ) (p := fun z => p z.1)
    (V := fun z => Pairs (ZMod (p z.1)) (M z.1).V (N z.1).V)
    (cs := fun z => (paired (M z.1).coords.endomorphisms (N z.1).coords.endomorphisms).tests) (xs := fun z => ys z.1)
    ((h.jointWidth r).liftFin l) (hy.liftFin l)
  have mul := ((h.liftFin l).liftFin n).jointMul ((r.liftFin l).liftFin n) (fun z => T z.1) S left right
  let f := fun i (a b : Pairs (ZMod (p i)) (M i).V (N i).V) =>
    Elimination.row (paired (M i).coords.endomorphisms (N i).coords.endomorphisms).tests (a*b)
  have body := Restrict.flatMap_word (Γ := Δ) (l := fun z => ys z.1)
    (f := fun z => f z.1 (T z)) ((Elimination.count hy).liftFin l) mul
  have all := Restrict.flatMap_word (l := xs)
    (f := fun i a => (ys i).flatMap (f i a)) (Elimination.count hx) body
  exact (((Elimination.count hx).mul (Elimination.count hy)).put.append all).congr
    (fun _ => (Operators.cross_eq ..).symm)

theorem jointExtend (xs ys : ∀ a, List (Pairs (ZMod (p a)) (M a).V (N a).V))
    (hx : Word Γ (fun a => Elimination.rows (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests (xs a)))
    (hy : Word Γ (fun a => Elimination.rows (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests (ys a))) :
    Word Γ (fun a => Elimination.rows (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests
      (extendRows ((xs a).map (LinearMap.mulLeft (ZMod (p a)))) (ys a))) :=
  (Elimination.append_rows hy (h.jointCross r xs ys hx hy)).congr fun i =>
    congrArg (Elimination.rows (paired (M i).coords.endomorphisms (N i).coords.endomorphisms).tests) (Operators.extend_eq ..).symm

set_option maxHeartbeats 480000 in
theorem jointAdjoin (xs : ∀ a, List (Pairs (ZMod (p a)) (M a).V (N a).V))
    (hx : Word Γ (fun a => Elimination.rows (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests (xs a))) :
    Word Γ (fun a => Elimination.rows (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests
      (GI.Vector.Affine.Matrix.adjoin (paired (M a).coords.endomorphisms (N a).coords.endomorphisms) (xs a))) := by
  let cs := fun i => (paired (M i).coords.endomorphisms (N i).coords.endomorphisms).tests
  let n := fun i => (cs i).length
  let ops := fun i => (xs i).map (LinearMap.mulLeft (ZMod (p i)))
  let l := fun i => saturate (cs i) (ops i) [1]
  let v := fun i j => Elimination.rows (cs i) (l i j)
  let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
  have first : Word Γ (fun i => v i 0) := Elimination.singleton (h.jointOne r)
  have next : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    have h' := (h.liftFin n).pull (Δ := Δ) id some (fun _ _ => rfl)
    have r' := (r.liftFin n).pull (Δ := Δ) id some (fun _ _ => rfl)
    have hx' : Word Δ (fun z => Elimination.rows (cs z.1) (xs z.1)) :=
      (hx.liftFin n).pull id some (fun _ _ => rfl)
    let ys := fun z : Σ i, Fin (n i) => l z.1 z.2.val
    have he := h'.jointExtend r' (fun z => xs z.1) ys hx' (Word.input Δ none)
    have out := Elimination.echelon (Γ := Δ) (p := fun z => p z.1)
      (V := fun z => Pairs (ZMod (p z.1)) (M z.1).V (N z.1).V)
      (fun z => cs z.1) (fun z => extendRows (ops z.1) (ys z)) h'.prime (h'.jointWidth r') he
    apply out.congr
    intro z
    dsimp only [v,ys,l]
    rw [saturate]
  exact Word.iterateFin (v := v) first (h.jointWidth r) next
    (Elimination.capacity_num h.prime ((h.jointWidth r).add (Num.const _ 1)) (h.jointWidth r))
    (fun _ _ _ => Operators.saturate_bound ..)

end GI.RAM.First.Quartic.Inflation.Affine.Data
