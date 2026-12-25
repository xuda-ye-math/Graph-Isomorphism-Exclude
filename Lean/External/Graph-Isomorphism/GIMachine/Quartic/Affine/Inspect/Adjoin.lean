module

public import GIMachine.Quartic.Affine.Operators.End
public import GIMachine.Quartic.Affine.Operators.Saturate
public import GIReduce.Vector.Affine.Principal.LayerRows

@[expose] public section

/-!
# Algebra generation in the full endomorphism space

The intermediate layer may contain more than the original action
operators. All products and reductions therefore use the full
endomorphism probes. Rows stay in the semantic saturation order.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)

include h

theorem endCross (xs ys : ∀ a, List (Module.End (ZMod (p a)) (M a).V))
    (hx : Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests (xs a)))
    (hy : Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests (ys a))) :
    Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests
      ((xs a ×ˢ ys a).map fun z => z.1 * z.2)) := by
  let l := fun i => (xs i).length
  let r := fun i => (ys i).length
  let Δ := Γ.bindFin l
  let n := fun z : Σ i, Fin (l i) => r z.1
  let T := fun z : Σ i, Fin (l i) => (xs z.1).get z.2
  let S := fun z : Σ b, Fin (n b) => (ys z.1.1).get z.2
  have left := (Elimination.all_rows h.endWidth hx).liftFin n
  have right := Elimination.all_rows (Γ := Δ) (p := fun z => p z.1)
    (V := fun z => Module.End (ZMod (p z.1)) (M z.1).V)
    (cs := fun z => (M z.1).coords.endomorphisms.tests) (xs := fun z => ys z.1)
    (h.endWidth.liftFin l) (hy.liftFin l)
  have mul := ((h.liftFin l).liftFin n).endMul (fun z => T z.1) S left right
  let f := fun i (a b : Module.End (ZMod (p i)) (M i).V) =>
    Elimination.row (M i).coords.endomorphisms.tests (a*b)
  have body := Restrict.flatMap_word (Γ := Δ) (l := fun z => ys z.1)
    (f := fun z => f z.1 (T z)) ((Elimination.count hy).liftFin l) mul
  have all := Restrict.flatMap_word (l := xs)
    (f := fun i a => (ys i).flatMap (f i a)) (Elimination.count hx) body
  exact (((Elimination.count hx).mul (Elimination.count hy)).put.append all).congr
    (fun _ => (Operators.cross_eq ..).symm)

theorem endExtend (xs ys : ∀ a, List (Module.End (ZMod (p a)) (M a).V))
    (hx : Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests (xs a)))
    (hy : Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests (ys a))) :
    Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests
      (extendRows ((xs a).map (LinearMap.mulLeft (ZMod (p a)))) (ys a))) :=
  (Elimination.append_rows hy (h.endCross xs ys hx hy)).congr fun i =>
    congrArg (Elimination.rows (M i).coords.endomorphisms.tests) (Operators.extend_eq ..).symm

set_option maxHeartbeats 480000 in
theorem endAdjoin (xs : ∀ a, List (Module.End (ZMod (p a)) (M a).V))
    (hx : Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests (xs a))) :
    Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests
      (GI.Vector.Affine.Matrix.adjoin (M a).coords.endomorphisms (xs a))) := by
  let cs := fun i => (M i).coords.endomorphisms.tests
  let n := fun i => (cs i).length
  let ops := fun i => (xs i).map (LinearMap.mulLeft (ZMod (p i)))
  let l := fun i => saturate (cs i) (ops i) [1]
  let v := fun i j => Elimination.rows (cs i) (l i j)
  let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
  have first : Word Γ (fun i => v i 0) := Elimination.singleton h.endOne
  have next : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    have h' := (h.liftFin n).pull (Δ := Δ) id some (fun _ _ => rfl)
    have hx' : Word Δ (fun z => Elimination.rows (cs z.1) (xs z.1)) :=
      (hx.liftFin n).pull id some (fun _ _ => rfl)
    let ys := fun z : Σ i, Fin (n i) => l z.1 z.2.val
    have he := h'.endExtend (fun z => xs z.1) ys hx' (Word.input Δ none)
    have out := Elimination.echelon (Γ := Δ) (p := fun z => p z.1)
      (V := fun z => Module.End (ZMod (p z.1)) (M z.1).V)
      (fun z => cs z.1) (fun z => extendRows (ops z.1) (ys z)) h'.prime h'.endWidth he
    apply out.congr
    intro z
    dsimp only [v,ys,l]
    rw [saturate]
  exact Word.iterateFin (v := v) first h.endWidth next
    (Elimination.capacity_num h.prime (h.endWidth.add (Num.const _ 1)) h.endWidth)
    (fun _ _ _ => Operators.saturate_bound ..)

end GI.RAM.First.Quartic.Inflation.Affine.Data
