module

public import GIReduce.Auxiliary.Residue.RowTest
public import GIReduce.Position.Budget.Effective

@[expose] public section

/-!
# One ordinary transporter at the first failed test

The success test uses the supplied generators. Only a failure invokes
the full subspace algorithm. The output of that call is already a
proper coset cover or a certificate of emptiness.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
open GI.Position.Batches GI.Auxiliary.Common GI.FiniteAlgebra.Transport
variable {G : Type*} [Group G]
open GI.Position GI.Position.Batches.Ordinary GI.Position.Batches.Mixed

def allowance (s : ℕ) := 2^((2*BudgetTest.alternatingConstant + 2700)*
  max 1 s*Primitive.height (Primitive.height (max 1 s)))

structure Restriction (T : G → Prop) (s : ℕ) where
  answer : Option (GeneratorCoset G)
  covers : ∀ g, T g → g ∈ answers answer
  proper : answers answer ≠ Set.univ
  small : ∀ w, answer = some w → w.generators.length ≤ s*s
  requests : ℕ
  bound : requests ≤ allowance s

def Restriction.weaken {s : ℕ} {T W : G → Prop} (z : Restriction T s)
    (h : ∀ g, W g → T g) : Restriction W s :=
  {z with covers := fun g hg => z.covers g (h g hg)}

inductive Test (T : G → Prop) (s : ℕ) where
  | full (all : ∀ g, T g)
  | proper (z : Restriction T s)

structure Access (G : Type*) [Group G] (s : ℕ) where
  X : Type
  ι : Type
  cardinal : Fintype X
  points : DecidableEq X
  indices : DecidableEq ι
  letters : @Letters X ι cardinal indices
  size : @Fintype.card X cardinal = s
  input : @Letters.Input X ι cardinal points indices letters
  project : letters.Product →* G
  surj : Function.Surjective project

attribute [instance] Access.cardinal Access.points Access.indices

namespace Access

variable {s : ℕ} (L : Access G s)

def gens := L.input.generators.map L.project

theorem top : listGroup L.gens = ⊤ := by
  rw [gens,listGroup_map,L.input.generated,Subgroup.map_top,MonoidHom.range_eq_top]
  exact L.surj

def linear (ρ : LinearRight F G D) : ProjectiveRight F G D where
  act g := LinearEquiv.ofLinearMap (ρ.act g) (ρ.act g⁻¹)
    (LinearMap.ext fun v => ρ.vectors.inv_act v g) (LinearMap.ext fun v => ρ.vectors.act_inv v g)
  act_mul g h := ⟨1, fun v => by rw [Units.val_one,one_smul]; exact ρ.act_mul g h v⟩

variable [DecidableEq F] [Finite F] {p k n r : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F D) (ρ : LinearRight F G D)
  (xs ys : Fin r → List D)

def restrict (h : ¬ ∀ g, Rows.works ρ xs ys g) :
    Restriction (Rows.works ρ xs ys) s := by
  let ops := Operations.ofFieldBasis L.X d
  let z := L.input.solve ops d b xs ys L.project (linear ρ)
  have e := L.input.effective_transport d b xs ys L.project (linear ρ) L.surj
  have he : answers z = {g | Rows.works ρ xs ys g} := e.1
  exact ⟨z,fun g hg => he.ge hg,fun f => h fun g => he.le (f.ge (Set.mem_univ g)),
    by rw [← L.size]; exact e.2.1,
    L.input.count ops d ((linear ρ).comap L.project) b xs ys,
    e.2.2.trans (congrArg allowance L.size).le⟩

def test : Test (Rows.works ρ xs ys) s :=
  if h : Rows.accepts (Coordinates.fromBasis b) ρ xs ys L.gens = true then
    .full ((Rows.accepts_iff _ _ _ _ L.top).mp h)
  else .proper (L.restrict d b ρ xs ys (fun e => h ((Rows.accepts_iff _ _ _ _ L.top).mpr e)))

end Access

end GI.Auxiliary.Residue
