module

public import GIMachine.Quartic.Solvable.Selection.Central
public import GIMachine.Quartic.Solvable.Selection.Kernel

@[expose] public section

/-!
# Representing scalar units by their action on the spanning list

The representation need not expose a basis of the generated algebra.
It uses the ordered operator tests of the restricted linear action.
Products, equality and the identity are computed in those coordinates.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

open GI.RAM.Quartic.Operators (product identity pack)
open GI.RAM.Quartic.Inspect (equal)

def scalar (B : Frame) (a : List B.N.G) (x : (B.N.algebra (listGroup a))ˣ) :=
  GI.RAM.Quartic.Elimination.row (B.N.algebraData a).tests x.val

theorem units (h : Data Γ F) (a : ∀ i, List (F i).N.G) :
    Multiplicative.Data Γ (fun i => ((F i).N.algebra (listGroup (a i)))ˣ)
      (fun i => scalar (F i) (a i)) := by
  let ρ := fun i => ((F i).N.restrict (a i)).action
  let c := fun i => (F i).N.coords
  let xs := fun i => ((F i).N.algebraData (a i)).tests
  have len : Num Γ (fun i => (xs i).length) :=
    (h.span.mul h.width).congr (fun i => ((ρ i).opTests_length (c i)).symm)
  refine ⟨⟨_,(len.add (Num.const Γ 1)).add (len.mul h.prime),?_⟩,?_,?_,?_⟩
  · intro i x
    exact GI.RAM.Quartic.Coeff.vector_length (xs i) (fun f => f x.val)
  · exact identity ρ c h.width h.basis
  · intro β Δ e inc x y hx hy
    have d := h.pull e inc.port inc.value
    exact product (fun z => ρ (e z)) (fun z => c (e z))
      (fun z => (x z).val) (fun z => (y z).val) d.prime d.width d.basis hx hy
  · intro β Δ e _ x y hx hy
    apply (equal (fun z => (F (e z)).N.algebraData (a (e z)))
      (fun z => (x z).val) (fun z => (y z).val) hx hy).congr
    intro i
    exact congrArg bit (propext Units.val_injective.eq_iff)

theorem scalarImage (ev : Evaluates) (h : Data Γ F) (a : ∀ i, List (F i).N.G)
    (x : ∀ i, ((F i).N.algebra (listGroup (a i)))ˣ) (g : ∀ i, (F i).N.G)
    (hg : Scan.Table Γ (fun i => (F i).act (g i)))
    (he : ∀ i, (x i).val.val = (F i).N.action.act (g i)) :
    Word Γ (fun i => scalar (F i) (a i) (x i)) := by
  apply pack (fun i => ((F i).N.restrict (a i)).action) (fun i => (F i).N.coords)
    (fun i => (x i).val) h.width
  apply (ev.images h g hg).congr
  intro i
  rw [he]
  rfl

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
