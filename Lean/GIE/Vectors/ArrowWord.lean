module

public import GIE.Vectors.Select
public import GIMachine.Quartic.Affine.Inspect.Central

@[expose] public section

/-! # Rank-one rows with a prescribed output space

Adapted from GI.RAM.Quartic.Operators.Full.generators. The output
vectors here are the selected short list, independent of the probes.
-/

namespace GIE.Vectors

open GI GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra

theorem arrow_code {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] (a : Coordinates (ZMod p) V)
    (l : List V) :
    rows a.endomorphisms.tests (arrows a l) =
      Codec.nat.put (a.tests.length*l.length) ++ a.tests.flatMap (fun c =>
        l.flatMap (fun v => row a.endomorphisms.tests (c.smulRight v))) := by
  have eq (cs : List (V →ₗ[ZMod p] ZMod p)) :
      (cs ×ˢ l).map (fun z => z.1.smulRight z.2) =
        cs.flatMap (fun c => l.map (fun v => c.smulRight v)) := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.product_cons,List.map_append,List.map_map,ih,List.flatMap_cons]
      rfl
  simp only [rows,Codec.list,List.length_map,arrows,List.length_product]
  rw [eq]
  simp only [List.flatMap_map,List.flatMap_assoc,row]
  rfl

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, FiniteDimensional (ZMod (p i)) (V i)]

theorem arrow_word (a : ∀ i, Coordinates (ZMod (p i)) (V i)) (s : ∀ i, List (V i))
    (hp : Num Γ p) (ha : Num Γ (fun i => (a i).tests.length))
    (hx : Word Γ (fun i => rows (a i).tests (a i).gens))
    (hs : Word Γ (fun i => rows (a i).tests (s i))) :
    Word Γ (fun i => rows (a i).endomorphisms.tests (arrows (a i) (s i))) := by
  let l := fun i => (a i).tests.length
  let r := fun i => (s i).length
  let Δ := Γ.bindFin l
  let m := fun z : Σ i, Fin (l i) => r z.1
  let j := fun z : Σ i, Fin (l i) => (a z.1).tests.get z.2
  let v := fun z : Σ b, Fin (m b) => (s z.1.1).get z.2
  have hv := all_rows (Γ := Δ) (p := fun z => p z.1) (V := fun z => V z.1)
    (cs := fun z => (a z.1).tests) (xs := fun z => s z.1)
    (ha.liftFin l) (hs.liftFin l)
  have h := Operators.Full.rank_one (Γ := Δ.bindFin m) (p := fun z => p z.1.1)
    (V := fun z => V z.1.1) (fun z => a z.1.1)
    ((hp.liftFin l).liftFin m) ((ha.liftFin l).liftFin m) ((hx.liftFin l).liftFin m)
    (fun z => z.1.2) ((Num.finIndex Γ l).liftFin m) v hv
  let f := fun i (c : V i →ₗ[ZMod (p i)] ZMod (p i)) (x : V i) =>
    row (a i).endomorphisms.tests (c.smulRight x)
  have body := First.Restrict.flatMap_word (Γ := Δ) (l := fun z => s z.1)
    (f := fun z => f z.1 (j z)) ((count hs).liftFin l) h
  have all := First.Restrict.flatMap_word (l := fun i => (a i).tests)
    (f := fun i c => (s i).flatMap (f i c)) ha body
  exact ((ha.mul (count hs)).put.append all).congr fun _ => (arrow_code ..).symm

end GIE.Vectors
