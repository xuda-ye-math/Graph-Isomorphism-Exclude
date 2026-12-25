module

public import GITheory.LogSquared.Exceptional.Nodes
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

@[expose] public section

/-!
# Restriction to the signed simple generators
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

variable {G ι : Type*} [Group G] (D : Datum G ι)

def signed : D.simple ⊕ D.simple → ι := Sum.elim Subtype.val (fun i => D.neg i.val)

theorem signed_generate (gen : D.Generated) : (⨆ i, D.X (signed D i)) = ⊤ := by
  apply top_unique
  rw [← show Subgroup.closure _ = ⊤ from gen]
  apply (Subgroup.closure_le _).mpr
  rintro x ⟨i,hx|hx⟩
  · exact (le_iSup (fun j => D.X (signed D j)) (Sum.inl i)) hx
  exact (le_iSup (fun j => D.X (signed D j)) (Sum.inr i)) hx

structure System (A : Subgroup (MulAut G)) : Prop where
  perm : PermutesRoots A D.X
  inj : Function.Injective D.X
  laws : Walls D
  sep : D.Separated
  keeps : ∀ a : A, D.U.map a.val.toMonoidHom = D.U
  normal : normalizer (D.H : Set G) = D.N
  torus : ∀ a : A, D.H.map a.val.toMonoidHom = D.H
  descent : Descent D

namespace System
variable {D} {A : Subgroup (MulAut G)} (s : System D A)

def action : A →* Equiv.Perm D.simple :=
  nodes D s.perm s.inj s.laws s.sep s.keeps s.normal s.torus s.descent

theorem fixed (a : s.action.ker) (i : D.simple ⊕ D.simple) :
    (D.X (signed D i)).map a.val.val.toMonoidHom = D.X (signed D i) := by
  have he : s.action a.val = 1 := a.property
  have hf (j : D.simple) : roots D s.perm s.inj a.val j = j.val :=
    congrArg Subtype.val (DFunLike.congr_fun he j)
  rw [← roots_apply D s.perm s.inj]
  apply congrArg D.X
  cases i with
  | inl i => exact hf i
  | inr i =>
    change roots D s.perm s.inj a.val (D.neg i) = D.neg i
    have h := conjugate_rep D s.perm s.inj s.laws s.sep s.keeps s.normal s.torus s.descent a.val i i
    change D.σ (D.rep (s.action a.val i)) _ = _ at h
    rw [he,Equiv.Perm.one_apply,hf,s.laws.flip] at h
    exact h.symm

theorem solvable [Finite D.simple] (hc : Nat.card D.simple ≤ 4)
    (hk : Group.IsSolvable s.action.ker) : Group.IsSolvable A := by
  have : Group.IsSolvable (Equiv.Perm D.simple) := Equiv.Perm.isSolvable hc
  apply Group.isSolvable_of_ker_le_range s.action.ker.subtype s.action
  rw [subtype_range]

end System

end GI.LogSquared.Exceptional
end

