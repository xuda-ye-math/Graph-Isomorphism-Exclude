module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Closure
public import GIMachine.Quartic.Affine.Inspect.Central
public import GIReduce.Abelian.Types.Annihilator

@[expose] public section

/-!
# Annihilating a list of entry directions

The constraints probe the first component of each pair. Applying the
same row operations to the full pair records exactly which operators
on the leaf can accompany an annihilator on the entry.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra GI.Abelian.Types

variable {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (ZMod p) M]
    (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    (c : Coordinates (ZMod p) M) (xs : List M)

def localTests : List (Pairs (ZMod p) M V →ₗ[ZMod p] ZMod p) :=
  (xs ×ˢ c.tests).map fun z => z.2.comp (leftEval (ZMod p) V z.1)

theorem localTests_eq : tests (localTests V c xs) = localProbes V c xs := by
  rw [tests,localTests,List.map_map]
  rfl

theorem localValues (T : Pairs (ZMod p) M V) : row (localTests V c xs) T =
    Coeff.vector (xs ×ˢ c.tests) (fun z => z.2 (T.1 z.1)) := by
  rw [row,values,localTests,List.map_map]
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

set_option maxHeartbeats 680000 in
theorem jointProbe (xs : ∀ a, List (M a).V)
    (hx : Word Γ (fun a => Elimination.rows (M a).coords.tests (xs a)))
    (T : ∀ a, Pairs (ZMod (p a)) (M a).V (N a).V)
    (ht : Word Γ (fun a => Elimination.row
      (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests (T a))) :
    Word Γ (fun a => Elimination.row
      (Elimination.localTests (N a).V (M a).coords (xs a)) (T a)) := by
  let cs := fun a => (M a).coords.tests
  let k := fun a => (xs a).length
  let f := fun a (x : (M a).V) (c : (M a).V →ₗ[ZMod (p a)] ZMod (p a)) => c ((T a).1 x)
  apply (Operators.flatten xs cs f h.width ?_).congr
  · exact fun _ => (Elimination.localValues ..).symm
  apply Coeff.write_matrix (Elimination.count hx)
  have hc : Num Γ (fun a => (M a).coords.endomorphisms.tests.length) :=
    ((Elimination.width ht).sub r.endWidth).congr fun _ => by
      simp only [paired,List.length_append,List.length_map,Nat.add_sub_cancel]
  have tl := (Elimination.splitRows (fun a => (M a).coords.endomorphisms)
    (fun a => (N a).coords.endomorphisms) T hc ht).1
  exact (h.liftFin k).endEval (fun z => (T z.1).1)
    (fun z => (xs z.1).get z.2) (tl.liftFin k) (Elimination.all_rows h.width hx)

set_option maxHeartbeats 560000 in
theorem jointAnnihilator (xs : ∀ a, List (M a).V)
    (hx : Word Γ (fun a => Elimination.rows (M a).coords.tests (xs a)))
    (ts : ∀ a, List (Pairs (ZMod (p a)) (M a).V (N a).V))
    (ht : Word Γ (fun a => Elimination.rows
      (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests (ts a))) :
    Word Γ (fun a => Elimination.rows
      (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests
      (kernelRows (ts a) (localProbes (N a).V (M a).coords (xs a)))) := by
  let cs := fun a => Elimination.localTests (N a).V (M a).coords (xs a)
  let ds := fun a => (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests
  let k := fun a => (ts a).length
  have hc : Num Γ (fun a => (cs a).length) := ((Elimination.count hx).mul h.width).congr
    fun _ => by simp only [cs,Elimination.localTests,List.length_map,List.length_product]
  have hv : Word Γ (fun a => Elimination.rows (cs a) (ts a)) := by
    have hall := Elimination.all_rows (p := p)
      (V := fun a => Pairs (ZMod (p a)) (M a).V (N a).V) (cs := ds) (xs := ts) (h.jointWidth r) ht
    have hw := (h.liftFin k).jointProbe (r.liftFin k) (fun z => xs z.1) (hx.liftFin k)
      (fun z => (ts z.1).get z.2) hall
    have hm := Elimination.map_rows (I := fun a => Pairs (ZMod (p a)) (M a).V (N a).V)
      (l := ts) (cs := cs) (fun _ => id) (Elimination.count ht) hw
    exact hm.congr fun _ => by rw [List.map_id]
  apply (Elimination.kernel_with cs ds ts h.prime hc (h.jointWidth r) hv ht).congr
  intro a
  dsimp only [cs]
  rw [Elimination.localTests_eq]


end GI.RAM.First.Quartic.Inflation.Affine.Data
