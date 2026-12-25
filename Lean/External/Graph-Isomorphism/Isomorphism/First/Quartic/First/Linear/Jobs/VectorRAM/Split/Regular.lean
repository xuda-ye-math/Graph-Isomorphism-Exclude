module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Thin
public import GIMachine.Quartic.Affine.Operators.Generators
public import GITheory.Abelian.Types.RegularCopies

@[expose] public section

/-!
# The regular action in the probe's reduced coordinates
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Split

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image

namespace Probe

open GI.FiniteAlgebra GI.RAM.Quartic GI.RAM.Quartic.Elimination

variable {α : Type} {Γ : Formula.Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {G V : α → Type} [∀ i, Group (G i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, Module.Finite (ZMod (p i)) (V i)]
    (ρ : ∀ i, LinearRight (ZMod (p i)) (G i) (V i))
    (a : ∀ i, Coordinates (ZMod (p i)) (V i))
    (hp : Num Γ p) (hc : Num Γ (fun i => (a i).tests.length))
    (hb : Word Γ (fun i => Elimination.rows (a i).tests (a i).gens))
    (s : ∀ i, List (G i)) (hs : Num Γ (fun i => (s i).length))
    (hg : Word (Γ.bindFin fun i => (s i).length)
      (fun z => Elimination.rows (a z.1).tests ((a z.1).gens.map ((ρ z.1).act ((s z.1).get z.2)))))
    (full : ∀ i, listGroup (s i) = ⊤)

include hp hc hb hs hg

local notation "D" => fun i => LinearRight.opCoordinates (ρ i) (s i) (a i) (full i)

theorem basis :
    Word Γ (fun i => Elimination.rows (D i).thin.tests (D i).thin.gens) :=
  Thin.basis D hp (Operators.width ρ a hc hb) (Operators.generators ρ a hp hc hb s hs hg full)

theorem one :
    Word Γ (fun i => row (D i).thin.tests 1) :=
  Thin.single D hp (Operators.width ρ a hc hb) (Operators.generators ρ a hp hc hb s hs hg full)
    (fun _ => 1) (Operators.identity ρ a hc hb)

set_option maxHeartbeats 395000 in
omit hs hg [∀ i, Module.Finite (ZMod (p i)) (V i)] in
theorem products (g : ∀ i, G i)
    (hw : Word Γ (fun i => Elimination.rows (a i).tests ((a i).gens.map ((ρ i).act (g i)))))
    (l : ∀ i, List (ρ i).operators)
    (hx : Word Γ (fun i => Elimination.rows ((ρ i).opTests (a i)) (l i))) :
    Word Γ (fun i => Elimination.rows ((ρ i).opTests (a i))
      ((l i).map (fun u => (ρ i).element (g i) * u))) := by
  let n := fun i => (l i).length
  have ht := Operators.pack ρ a (fun i => (ρ i).element (g i)) hc hw
  have prod := Operators.product (Γ := Γ.bindFin n) (p := fun z => p z.1)
    (G := fun z => G z.1) (V := fun z => V z.1) (fun z => ρ z.1) (fun z => a z.1)
    (fun z => (ρ z.1).element (g z.1)) (fun z => (l z.1).get z.2)
    (hp.liftFin n) (hc.liftFin n) (hb.liftFin n) (ht.liftFin n)
    (Elimination.all_rows (p := p) (V := fun i => (ρ i).operators) (xs := l)
      (cs := fun i => (ρ i).opTests (a i)) (Operators.width ρ a hc hb) hx)
  exact Elimination.map_rows (p := p) (V := fun i => (ρ i).operators)
    (I := fun i => (ρ i).operators) (l := l) (cs := fun i => (ρ i).opTests (a i))
    (fun i u => (ρ i).element (g i) * u) (Elimination.count hx) prod

theorem action (g : ∀ i, G i)
    (hw : Word Γ (fun i => Elimination.rows (a i).tests ((a i).gens.map ((ρ i).act (g i))))) :
    Word Γ (fun i => Elimination.rows (D i).thin.tests
      ((D i).thin.gens.map ((GI.Abelian.Types.Regular.lifted (ρ i)).act (g i)))) := by
  let l := fun i => (D i).thin.gens
  have width := Operators.width ρ a hc hb
  have matrix := Operators.generators ρ a hp hc hb s hs hg full
  have hx : Word Γ (fun i => Elimination.rows (D i).tests (l i)) :=
    Elimination.echelon (fun i => (D i).tests) (fun i => (D i).gens) hp width matrix
  have e := Thin.reduced D hp width matrix
    (fun i => (l i).map (fun u => (ρ i).element (g i) * u))
    (products ρ a hp hc hb g hw l hx)
  apply e.congr
  intro i
  apply congrArg (Elimination.rows (D i).thin.tests)
  apply List.map_congr_left
  intro u _
  rfl

end Probe

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
