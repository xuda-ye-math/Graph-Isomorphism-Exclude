module

public import GIMachine.Quartic.Affine.Operators.Frame
public import GITheory.Abelian.Types.RegularCopies

@[expose] public section

/-!
# Left multiplication on regular operators

A matrix on the component gives a single row of its operator algebra.
Multiplying every supplied operator by this row in the specified order
gives the action matrix of the regular probe.
-/

namespace GI.RAM.Quartic.Operators

open Formula GI.FiniteAlgebra GI.Abelian.Types Elimination

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {G V : α → Type} [∀ i, Group (G i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    (ρ : ∀ i, LinearRight (ZMod (p i)) (G i) (V i))
    (a : ∀ i, Coordinates (ZMod (p i)) (V i))
    (hp : Num Γ p) (ha : Num Γ (fun i => (a i).tests.length))
    (hb : Word Γ (fun i => rows (a i).tests (a i).gens))

include hp ha hb

theorem regularAction (g : ∀ i, G i)
    (hg : Word Γ (fun i => rows (a i).tests ((a i).gens.map ((ρ i).act (g i)))))
    (xs : ∀ i, List (ρ i).operators)
    (hx : Word Γ (fun i => rows ((ρ i).opTests (a i)) (xs i))) :
    Word Γ (fun i => rows ((ρ i).opTests (a i))
      ((xs i).map ((Regular.lifted (ρ i)).act (g i)))) := by
  let k := fun i => (xs i).length
  let e := fun i => (ρ i).element (g i)
  have hw := width ρ a ha hb
  have he := pack ρ a e ha hg
  have hs := all_rows hw hx
  have ht := product (Γ := Γ.bindFin k) (p := fun z => p z.1)
    (G := fun z => G z.1) (V := fun z => V z.1)
    (fun z => ρ z.1) (fun z => a z.1) (fun z => e z.1) (fun z => (xs z.1).get z.2)
    (hp.liftFin k) (ha.liftFin k) (hb.liftFin k) (he.liftFin k) hs
  exact map_rows (l := xs) (cs := fun i => (ρ i).opTests (a i))
    (fun i => (Regular.lifted (ρ i)).act (g i)) (count hx) ht

end GI.RAM.Quartic.Operators
