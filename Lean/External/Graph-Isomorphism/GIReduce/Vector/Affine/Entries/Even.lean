module

public import GIReduce.Vector.Affine.Entries.Homogeneous
public import GIReduce.Position.Budget.Effective

@[expose] public section

/-!
# Exact transport in the even component of a natural factor

There is one block of letters. The ordinary subspace solver receives
the row basis of the homogeneous local module, the recognized
generators, and one line on each side. Counts here concern the
recursive requests of the position solver.
-/

noncomputable section

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

open Equiv Tables.Label.Decode
variable {w} [DecidableEq P] {i : w.Index}

namespace Natural

variable (t : w.Natural i)

open GI.Position.Batches Ordinary GI.Position.BudgetTest GI.Primitive Module

def block : Letters (Fin t.n) Unit where
  color _ := ()
  large _ := by
    simpa using (show 5 ≤ t.n from le_trans (by decide) t.large)

def blockEquiv : t.block.block () ≃ Fin t.n where
  toFun := Subtype.val
  invFun a := ⟨a,(t.block.layout.mem_fiber _ _).mpr rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

def productEquiv : t.block.Product ≃* Alt t.n where
  toFun g := t.blockEquiv.altCongrHom (g ())
  invFun g := fun _ => t.blockEquiv.altCongrHom.symm g
  left_inv g := by funext j; cases j; exact t.blockEquiv.altCongrHom.symm_apply_apply _
  right_inv g := t.blockEquiv.altCongrHom.apply_symm_apply _
  map_mul' g h := map_mul t.blockEquiv.altCongrHom _ _

def ordinary : t.block.Input where
  letters := List.finRange _
  complete := List.mem_finRange
  distinct := List.nodup_finRange _
  generators := t.generators.map t.productEquiv.symm.toMonoidHom
  generated := by
    rw [listGroup_map,t.generated,Subgroup.map_top_of_surjective _ t.productEquiv.symm.surjective]

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) (v u : w.system.Component i)

abbrev base (p : ℕ) [Fact p.Prime] := Basis.singleton (Fin 1) (ZMod p)

def runEven : Option (GeneratorCoset (Alt t.n)) :=
  t.ordinary.solve (Mixed.Operations.ofFieldBasis _ (base p)) (base p)
    (w.columnBasis i) (w.graphRows i v) (w.graphRows i u)
    t.productEquiv.toMonoidHom (t.evenAction hs hn)

def countEven : ℕ :=
  t.ordinary.count (Mixed.Operations.ofFieldBasis _ (base p)) (base p)
    ((t.evenAction hs hn).comap t.productEquiv.toMonoidHom) (w.columnBasis i)
    (w.graphRows i v) (w.graphRows i u)

def letterCap (n : ℕ) := 2 ^ ((2*alternatingConstant + 2700)*n*height (height n))

theorem even_exact :
    answers (t.runEven hs hn v u) =
      {g | (w.localAction i).act v (t.liftEven hs hn g) = u} ∧
    (∀ z, t.runEven hs hn v u = some z → z.generators.length ≤ t.n ^ 2) ∧
    t.countEven hs hn v u ≤ letterCap t.n := by
  obtain ⟨ha,hb,hc⟩ := t.ordinary.effective_transport (base p) (w.columnBasis i)
    (w.graphRows i v) (w.graphRows i u) t.productEquiv.toMonoidHom
    (t.evenAction hs hn) t.productEquiv.surjective
  refine ⟨ha.trans (Set.ext (t.even_iff hs hn v u)),?_,?_⟩
  · simpa only [runEven,sq,Fintype.card_fin] using hb
  · have h : 1 ≤ t.n := le_trans (by decide) t.large
    simpa only [countEven,letterCap,Letters.Input.size,Fintype.card_fin,max_eq_right h] using hc

end Natural
end GI.Vector.Affine.Job.Seed
