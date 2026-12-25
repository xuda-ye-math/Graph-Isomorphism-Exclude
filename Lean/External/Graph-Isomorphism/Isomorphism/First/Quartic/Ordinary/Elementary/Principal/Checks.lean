module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Annihilate
public import GIMachine.Quartic.Affine.LabelStep.Orbit
public import GIMachine.First.Affine.Chart.Letters.Last
public import GIReduce.Abelian.Types.Test

@[expose] public section

/-!
# Testing the right component of every annihilator row

A linear operator is zero precisely when it vanishes on every generator
under every coordinate probe. The product with a projector can therefore
be checked by comparing two encoded endomorphism rows.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra

theorem checks_products {F M V : Type} [Field F] [DecidableEq F]
    [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
    (d : Coordinates F V) (ts : List (Pairs F M V)) (e : Module.End F V) :
    checks d ts e = true ↔ ∀ T ∈ ts, T.2 * e = 0 := by
  constructor
  · intro h T ht
    ext v
    exact (checks_iff d ts e).mp h T (row_mem ht) v
  · intro h
    simp only [checks,List.all_eq_true,decide_eq_true_eq]
    intro T ht v _ t _
    have e0 : T.2 (e v) = 0 := DFunLike.congr_fun (h T ht) v
    rw [e0,map_zero]

end GI.Abelian.Types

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

set_option maxHeartbeats 460000 in
private theorem jointZero (T : ∀ a, Pairs (ZMod (p a)) (M a).V (N a).V)
    (ht : Word Γ (fun a => Elimination.row
      (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests (T a)))
    (e : ∀ a, Module.End (ZMod (p a)) (N a).V)
    (he : Word Γ (fun a => Elimination.row (N a).coords.endomorphisms.tests (e a))) :
    Num Γ (fun a => bit ((T a).2 * e a = 0)) := by
  have tr := (Elimination.splitRows (fun a => (M a).coords.endomorphisms)
    (fun a => (N a).coords.endomorphisms) T h.endWidth ht).2
  have hm := r.endMul (fun a => (T a).2) e tr he
  have hz := Elimination.zero_row (fun a => (N a).coords.endomorphisms.tests) r.endWidth
  apply (Principal.equal_num hm hz).congr
  intro a
  exact congrArg bit (propext (Principal.LabelStep.row_injective (N a)).eq_iff)

set_option maxHeartbeats 460000 in
theorem jointChecks (ts : ∀ a, List (Pairs (ZMod (p a)) (M a).V (N a).V))
    (ht : Word Γ (fun a => Elimination.rows
      (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests (ts a)))
    (e : ∀ a, Module.End (ZMod (p a)) (N a).V)
    (he : Word Γ (fun a => Elimination.row (N a).coords.endomorphisms.tests (e a))) :
    Num Γ (fun a => bit (checks (N a).coords (ts a) (e a) = true)) := by
  let k := fun a => (ts a).length
  let T := fun z : Σ i, Fin (k i) => (ts z.1).get z.2
  have hall := Elimination.all_rows (h.jointWidth r) ht
  have test := (h.liftFin k).jointZero (r.liftFin k) T hall (fun z => e z.1) (he.liftFin k)
  apply (GI.RAM.First.Affine.Chart.Letters.every (l := ts)
    (p := fun i t => t.2 * e i = 0) (Elimination.count ht) test).congr
  intro i
  exact congrArg bit (propext (checks_products ..).symm)


end GI.RAM.First.Quartic.Inflation.Affine.Data
