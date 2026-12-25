module

public import GIMachine.Quartic.Affine.Operators.Full

@[expose] public section

/-!
# Rank-one generators of the full endomorphism algebra

Read the coefficient of a spanning vector at the chosen probe,
scale the chosen output vector, and repeat for each input row.
The outer loop runs over probes and the inner loop over output
vectors, matching the rank-one list used by the commutant.
-/

namespace GI.RAM.Quartic.Operators.Full

open Formula GI.FiniteAlgebra Elimination

section

variable {p : ℕ} [Fact p.Prime] {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (a : Coordinates (ZMod p) V)

omit [FiniteDimensional (ZMod p) V] in
theorem rank_map (cs : List (V →ₗ[ZMod p] ZMod p)) :
    (cs ×ˢ a.gens).map (fun z => z.1.smulRight z.2) =
      cs.flatMap (fun c => a.gens.map (fun v => c.smulRight v)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.product_cons,List.map_append,List.map_map,ih,List.flatMap_cons]
    rfl

theorem rank_rows_eq : rows a.endomorphisms.tests a.endomorphisms.gens =
    Codec.nat.put (a.tests.length * a.gens.length) ++
      a.tests.flatMap (fun c => a.gens.flatMap (fun v => row a.endomorphisms.tests
        (c.smulRight v))) := by
  change rows _ a.rankOne = _
  simp only [rows,Codec.list,List.length_map,Coordinates.rankOne,List.length_product]
  rw [rank_map]
  simp only [List.flatMap_map,List.flatMap_assoc,row]
  rfl

end

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, FiniteDimensional (ZMod (p i)) (V i)]
    (a : ∀ i, Coordinates (ZMod (p i)) (V i)) (hp : Num Γ p)
    (ha : Num Γ (fun i => (a i).tests.length))
    (hx : Word Γ (fun i => rows (a i).tests (a i).gens))

include hp ha hx

set_option maxHeartbeats 800000 in
theorem rank_one (j : ∀ i, Fin (a i).tests.length) (hj : Num Γ (fun i => (j i).val))
    (v : ∀ i, V i) (hv : Word Γ (fun i => row (a i).tests (v i))) :
    Word Γ (fun i => row (a i).endomorphisms.tests (((a i).tests.get (j i)).smulRight (v i))) := by
  let m := fun i => (a i).gens.length
  have hc := value_at (Γ := Γ.bindFin m) (p := fun z => p z.1) (V := fun z => V z.1)
    (cs := fun z => (a z.1).tests) (x := fun z => (a z.1).gens.get z.2)
    (all_rows ha hx) (j := fun z => j z.1) (hj.liftFin m)
  have h := scale_row (Γ := Γ.bindFin m) (p := fun z => p z.1) (V := fun z => V z.1)
    (ds := fun z => (a z.1).tests) (x := fun z => v z.1)
    (hp.liftFin m) hc (hv.liftFin m)
  apply pack a (fun i => ((a i).tests.get (j i)).smulRight (v i)) ha
  exact map_rows (p := p) (V := V) (I := V) (l := fun i => (a i).gens)
    (cs := fun i => (a i).tests) (fun i => ((a i).tests.get (j i)).smulRight (v i)) (count hx) h

theorem generators :
    Word Γ (fun i => rows (a i).endomorphisms.tests (a i).endomorphisms.gens) := by
  let l := fun i => (a i).tests.length
  let r := fun i => (a i).gens.length
  let Δ := Γ.bindFin l
  let m := fun z : Σ i, Fin (l i) => r z.1
  let j := fun z : Σ i, Fin (l i) => (a z.1).tests.get z.2
  let v := fun z : Σ b, Fin (m b) => (a z.1.1).gens.get z.2
  have hv := all_rows (Γ := Δ) (p := fun z => p z.1) (V := fun z => V z.1)
    (cs := fun z => (a z.1).tests) (xs := fun z => (a z.1).gens)
    (ha.liftFin l) (hx.liftFin l)
  have h := rank_one (Γ := Δ.bindFin m) (p := fun z => p z.1.1)
    (V := fun z => V z.1.1) (fun z => a z.1.1)
    ((hp.liftFin l).liftFin m) ((ha.liftFin l).liftFin m) ((hx.liftFin l).liftFin m)
    (fun z => z.1.2) ((Num.finIndex Γ l).liftFin m) v hv
  let f := fun i (c : V i →ₗ[ZMod (p i)] ZMod (p i)) (x : V i) =>
    row (a i).endomorphisms.tests (c.smulRight x)
  have body := First.Restrict.flatMap_word (Γ := Δ) (l := fun z => (a z.1).gens)
    (f := fun z => f z.1 (j z)) ((count hx).liftFin l) h
  have all := First.Restrict.flatMap_word (l := fun i => (a i).tests)
    (f := fun i c => (a i).gens.flatMap (f i c)) ha body
  exact ((ha.mul (count hx)).put.append all).congr fun _ => (rank_rows_eq ..).symm

end GI.RAM.Quartic.Operators.Full
