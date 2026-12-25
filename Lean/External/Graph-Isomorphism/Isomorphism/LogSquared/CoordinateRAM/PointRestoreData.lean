module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreUnit

@[expose] public section

/-! # Expose only the shifted rows and action coefficients of a linear request -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq


open GI.RAM.ShortRead

variable {x : α → PointBoard} [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p) (main : ∀ _ : α, CFSG)
    (z : ∀ i, GeneratorCoset (x i).fixedGroup)


open GI.LogSquared.Models GI.LogSquared.Positions.Mixed
variable {F V : α → Type} [∀ i, Field (F i)] [∀ i, AddCommGroup (V i)]
    [∀ i, Module (F i) (V i)] [∀ i, Fact (x i).p.Prime]
    [∀ i, Finite (F i)] [∀ i, Algebra (ZMod (x i).p) (F i)]
    {e n : α → ℕ} (M : ∀ i, LineModel (x i).A (F i) (V i))
    (b : ∀ i, Basis (Fin (n i)) (F i) (V i)) (v w : ∀ i, V i) (t : ∀ i, (x i).upper)
    (c : ∀ _ : α, CoverFacts) (f : ∀ _ : α, PolarFacts)
    (field : ∀ i, Basis (Fin (e i)) (ZMod (x i).p) (F i))


variable (g : ∀ i, branch (z i))

abbrev jobs (i : α) := call (x i) (h i) (main i) (z i) (M i) (b i) (v i) (w i) (t i) (field i) (g i)

open GI.RAM.Quartic

theorem callInput
    (hp : Num Γ (fun i => (x i).p)) (hn : Num Γ n) (he : Num Γ e)
    (hm : Num Γ (fun i => (x i).points.length))
    (hs : PermList Γ (fun i => (selected (x i) (h i) (main i) (z i)).generators.map (perm z i)))
    (ha : Word Γ (fun i => (jobs h main z M b v w t field g i).matrices))
    (hr : Word Γ (fun i => (jobs h main z M b v w t field g i).rows
      (jobs h main z M b v w t field g i).request.rs))
    (ht : Word Γ (fun i => (jobs h main z M b v w t field g i).rows
      (jobs h main z M b v w t field g i).request.ts)) :
    LinearRAM.Input Γ (jobs h main z M b v w t field g) := by
  let D := fun i => request (x i) (h i) (main i) (z i) (M i) (b i) (v i) (w i) (t i) (g i)
  let : ∀ i, Module (ZMod (x i).p) (End (F i) (V i)) :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (F i))
  let : ∀ i, IsScalarTower (ZMod (x i).p) (F i) (End (F i) (V i)) :=
    fun _ => IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have hdim : Num Γ (fun i => (D i).dimension) := hn.mul hn
  refine ⟨⟨hp,hm,expandedWidth field (fun i => (D i).basis) hdim he,?_,
    expandedUnit field (fun i => (D i).basis) hp hdim he,ha⟩,hr,ht⟩
  apply Word.congr hs
  intro i
  exact congrArg (Codec.permutation _).list.put
    (SelectionRAM.internal_numbered (perm z i)
      (selected (x i) (h i) (main i) (z i)).generators).symm

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
