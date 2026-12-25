module

public import Isomorphism.LogSquared.ModelRAM.Linear

@[expose] public section

/-! # The regular action indexed by the actual cover table -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

structure Presentation where
  G : Type
  group : Group G
  dec : DecidableEq G
  table : CoverTable G

attribute [instance] Presentation.group Presentation.dec

namespace Presentation

variable (d : Presentation)

abbrev rows := d.table.rows
abbrev n := d.rows.length

def rank : d.G ≃ Fin d.n where
  toFun x := ⟨_,List.idxOf_lt_length_of_mem (d.table.all x)⟩
  invFun := d.rows.get
  left_inv _ := List.idxOf_get _
  right_inv i := Fin.ext (List.get_idxOf d.table.unique i)

instance : Finite d.G := Finite.of_injective d.rank d.rank.injective

def act : d.G →* Perm d.n :=
  d.rank.permCongrHom.toMonoidHom.comp (MulAction.toPermHom d.G d.G)

theorem action (x : d.G) (j : Fin d.n) : d.act x j = d.rank (x * d.rows.get j) := rfl

theorem faithful : Function.Injective d.act := by
  intro x y h
  have e := congrArg (fun p : Perm d.n => p (d.rank 1)) h
  change d.rank (x * d.rank.symm (d.rank 1)) = d.rank (y * d.rank.symm (d.rank 1)) at e
  simpa only [Equiv.symm_apply_apply,mul_one,Equiv.apply_eq_iff_eq] using e

end Presentation

end GI.LogSquared.Wide.Wire.ModelPlay
end
