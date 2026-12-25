module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Rows
public import GIMachine.Quartic.Elimination.Frame
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# Reading a generator action from a coordinate packet

The action matrices are stored consecutively with variable bit lengths.
The number of unary fields in each one is fixed by the two coordinate
counts. In particular, a list of zero-column rows still has row headers.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula Restrict GI.Faithful GI.FiniteAlgebra
open GI.RAM.Quartic (Coeff)

section Skip

variable {X : Type} (l : List X) (f : X → Bits) {k : ℕ}
    (hk : ∀ x w n, afterFields (f x ++ w) (k+n) = afterFields w n)

include hk

theorem skipMany (w : Bits) (n : ℕ) :
    afterFields (l.flatMap f ++ w) (l.length*k+n) = afterFields w n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.append_assoc,List.length_cons,Nat.succ_mul,
      Nat.add_comm (l.length*k),Nat.add_assoc,hk,ih]

theorem suffixAt (i : Fin l.length) :
    ∃ w, afterFields (l.flatMap f) (i.val*k) = f (l.get i) ++ w := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x l ih =>
    cases i using Fin.cases with
    | zero => exact ⟨l.flatMap f,by rw [Fin.val_zero,Nat.zero_mul,List.flatMap_cons]; rfl⟩
    | succ j =>
      rw [Fin.val_succ,Nat.succ_mul,Nat.add_comm,List.flatMap_cons,hk]
      exact ih j

end Skip

section Algebra

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (M : GI.Vector.Affine.Frame.{0,0,0} p P d)

def stride := M.coords.gens.length * (M.coords.tests.length+1) + 1

def imageWord (g : M.G) := rows M.coords (images M g)

theorem imageWord_eq (g : M.G) :
    imageWord M g = Codec.nat.put M.coords.gens.length ++ M.coords.gens.flatMap
      (fun x => row M.coords (M.action.act g x)) := by
  simp only [imageWord,rows,images,row,Codec.list,List.length_map,List.flatMap_map]

theorem skipImage (g : M.G) (w : Bits) (n : ℕ) :
    afterFields (imageWord M g ++ w) (stride M + n) = afterFields w n := by
  rw [stride,imageWord_eq,List.append_assoc,Nat.succ_add,after_succ]
  apply skipMany
  intro x u m
  exact Coeff.skip_vector M.coords.tests (fun c => c (M.action.act g x)) u m

theorem matrices_eq : matrices M = Codec.nat.put M.gens.length ++ M.gens.flatMap (imageWord M) := by
  let f := fun g => (images M g).map (values M.coords)
  change Codec.nat.put (M.gens.map f).length ++
    (M.gens.map f).flatMap Codec.nat.list.list.put = _
  rw [List.length_map,List.flatMap_map]
  rfl

theorem matrix_at (i : Fin M.gens.length) :
    let tail := afterFields (matrices M) (i.val * stride M + 1)
    before tail (afterFields tail (stride M)) = imageWord M (M.gens.get i) := by
  obtain ⟨w,he⟩ := suffixAt M.gens (imageWord M) (skipImage M) i
  dsimp only
  have hs : afterFields (imageWord M (M.gens.get i) ++ w) (stride M) = w :=
    skipImage M _ _ 0
  rw [matrices_eq,after_succ,he,hs,before_append]

end Algebra

section Access

variable {α : Type} {Γ : Context α} {p d : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}

theorem image_word (ht : Num Γ (fun a => (M a).coords.tests.length))
    (hc : Num Γ (fun a => (M a).coords.gens.length))
    (hw : Word Γ (fun a => matrices (M a)))
    (i : ∀ a, Fin (M a).gens.length) (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => imageWord (M a) ((M a).gens.get (i a))) := by
  let one := Num.const Γ 1
  have k := (hc.mul (ht.add one)).add one
  have tail := hw.afterFields ((hi.mul k).add one)
  exact (before_word tail (tail.afterFields k)).congr (fun a => matrix_at (M a) (i a))

end Access

end GI.RAM.First.Quartic.Inflation.Affine
