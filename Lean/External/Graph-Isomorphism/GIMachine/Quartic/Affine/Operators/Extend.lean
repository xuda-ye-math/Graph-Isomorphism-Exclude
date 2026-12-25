module

public import GIMachine.Quartic.Affine.Operators.Product

@[expose] public section

/-!
# Forming all left multiples in the semantic row order

For each operator in the outer list, run through the entire current
list. Append those rows after the original rows. This is the exact
ordered input of the next echelon reduction.
-/

namespace GI.RAM.Quartic.Operators

open Formula GI.FiniteAlgebra Elimination

section

variable {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    (cs : List (A →ₗ[ZMod p] ZMod p)) (xs ys : List A)

omit [Fact p.Prime] [Algebra (ZMod p) A] in
theorem blocks :
    (xs ×ˢ ys).map (fun z => z.1 * z.2) = xs.flatMap (fun x => ys.map (fun y => x * y)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.product_cons,List.map_append,List.map_map,ih,List.flatMap_cons]
    rfl

theorem extend_eq : extendRows (xs.map (LinearMap.mulLeft (ZMod p))) ys =
    ys ++ (xs ×ˢ ys).map (fun z => z.1 * z.2) := by
  unfold extendRows
  apply congrArg (ys ++ ·)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.product_cons,List.product_cons,List.map_append,List.map_append,
      List.map_map,List.map_map,ih]
    rfl

theorem cross_eq : rows cs ((xs ×ˢ ys).map fun z => z.1 * z.2) =
    Codec.nat.put (xs.length * ys.length) ++
      xs.flatMap (fun x => ys.flatMap (fun y => row cs (x * y))) := by
  simp only [rows,Codec.list,List.length_map,List.length_product]
  rw [blocks]
  simp only [List.flatMap_map,List.flatMap_assoc,row]
  rfl

end

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {G V : α → Type} [∀ i, Group (G i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    (ρ : ∀ i, LinearRight (ZMod (p i)) (G i) (V i))
    (a : ∀ i, Coordinates (ZMod (p i)) (V i))
    (xs ys : ∀ i, List (ρ i).operators) (hp : Num Γ p)
    (ha : Num Γ (fun i => (a i).tests.length))
    (hb : Word Γ (fun i => rows (a i).tests (a i).gens))
    (hx : Word Γ (fun i => rows ((ρ i).opTests (a i)) (xs i)))
    (hy : Word Γ (fun i => rows ((ρ i).opTests (a i)) (ys i)))

include ha hb in
theorem width : Num Γ (fun i => ((ρ i).opTests (a i)).length) :=
  ((count hb).mul ha).congr fun _ => (LinearRight.opTests_length ..).symm

include hp ha hb hx hy in
theorem cross :
    Word Γ (fun i => rows ((ρ i).opTests (a i)) ((xs i ×ˢ ys i).map fun z => z.1 * z.2)) := by
  let l := fun i => (xs i).length
  let r := fun i => (ys i).length
  let Δ := Γ.bindFin l
  let m := fun z : Σ i, Fin (l i) => r z.1
  let x := fun z : Σ i, Fin (l i) => (xs z.1).get z.2
  let y := fun z : Σ b, Fin (m b) => (ys z.1.1).get z.2
  have hw := width ρ a ha hb
  have hleft := (all_rows hw hx).liftFin m
  have hright := all_rows (Γ := Δ) (p := fun z => p z.1) (V := fun z => (ρ z.1).operators)
    (cs := fun z => (ρ z.1).opTests (a z.1)) (xs := fun z => ys z.1)
    (hw.liftFin l) (hy.liftFin l)
  have h := product (Γ := Δ.bindFin m) (p := fun z => p z.1.1)
    (G := fun z => G z.1.1) (V := fun z => V z.1.1)
    (fun z => ρ z.1.1) (fun z => a z.1.1) (fun z => x z.1) y
    ((hp.liftFin l).liftFin m) ((ha.liftFin l).liftFin m) ((hb.liftFin l).liftFin m) hleft hright
  let f := fun i (u v : (ρ i).operators) => row ((ρ i).opTests (a i)) (u * v)
  have body := First.Restrict.flatMap_word (Γ := Δ) (l := fun z => ys z.1)
    (f := fun z => f z.1 (x z)) ((count hy).liftFin l) h
  have all := First.Restrict.flatMap_word (l := xs)
    (f := fun i u => (ys i).flatMap (f i u)) (count hx) body
  exact (((count hx).mul (count hy)).put.append all).congr fun _ => (cross_eq ..).symm

include hp ha hb hx hy in
theorem extend :
    Word Γ (fun i => rows ((ρ i).opTests (a i))
      (extendRows ((xs i).map (LinearMap.mulLeft (ZMod (p i)))) (ys i))) :=
  (append_rows hy (cross ρ a xs ys hp ha hb hx hy)).congr fun i =>
    congrArg (rows ((ρ i).opTests (a i))) (extend_eq ..).symm

end GI.RAM.Quartic.Operators
