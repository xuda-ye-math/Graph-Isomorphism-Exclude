module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutKernel

@[expose] public section

/-! # Test a cut by ranging over sites instead of enumerating the quotient colors -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

open GI.Position.Batches Equiv
namespace CutTest
variable {G X ι S : Type} [Group G] [Group S] [Fintype X] [DecidableEq X]
    [DecidableEq ι] (A : Layout G X ι) (B : Finset X) (p : S →* A.ambient)
    (hp : ∀ g, Stable (p g).val.outer B) (g : S)

abbrev piece (x : X) := mask (p g).val.outer (B ∩ A.fiber (A.color x))
  ((hp g).inter (A.stable_fiber (A.color_eq (p g)) _))

theorem tiny_member {y : X} {i : ι} (h : y ∈ A.tiny B i) :
    y ∈ A.fiber i ∧ y ∉ B ∧ (A.fiber i \ B).card < 5 := by
  rw [Layout.tiny] at h
  split at h
  · exact ⟨(Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2,by assumption⟩
  simp at h

theorem criterion :
    g ∈ (A.observe B p hp).ker ↔ ∀ x, A.letter (A.color x) →
      Perm.sign (piece A B p hp g x) = 1 ∧
      (x ∉ B → (A.fiber (A.color x) \ B).card < 5 → (p g).val.outer x = x) := by
  constructor
  · intro h x hx
    refine ⟨A.observed_sign B p hp h _ hx,fun ho ht => ?_⟩
    exact (A.observed_fixed B p hp h ho
      (fun hk => ht.not_ge (((A.mem_kept B x).mp hk).2 hx))).1
  intro h
  apply MonoidHom.mem_ker.mpr
  funext j
  obtain ⟨hi,hl⟩ := Finset.mem_filter.mp j.property
  apply Prod.ext
  · obtain ⟨x,_,he⟩ := Finset.mem_image.mp hi
    change Perm.sign (mask (p g).val.outer (B ∩ A.fiber j.val)
      ((hp g).inter (A.stable_fiber (A.color_eq (p g)) _))) = 1
    rw [← he] at hl ⊢
    exact (h x hl).1
  apply Perm.ext
  intro x
  apply Subtype.ext
  change (p g).val.outer x.val = x.val
  obtain ⟨hf,out,lt⟩ := tiny_member A B (i := j.val) (y := x.val) x.property
  have e := (A.mem_fiber _ _).mp hf
  rw [← e] at hl lt
  exact (h x.val hl).2 out lt

end CutTest

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
