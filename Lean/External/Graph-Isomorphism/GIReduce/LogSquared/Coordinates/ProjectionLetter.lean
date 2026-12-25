module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Retained
public import GIReduce.LogSquared.Coordinates.RetainedSign

@[expose] public section

/-! # The forward outer permutation reads the retained letter product -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native.ExactAction

open Equiv GI.Vector.Source.Atoms GI.Vector.Coordinates
variable {G S τ Z : Type} [Group G] [Fintype S] [DecidableEq S] [DecidableEq τ]
    [Fintype Z] [DecidableEq Z] {Ω : Z → Type}
    [∀ z, Fintype (Ω z)] [∀ z, DecidableEq (Ω z)]
    (B : ∀ z, Fin 4 → Finset (Ω z)) (L : GI.Vector.Coordinates.Table G S τ (LetterType B))
    (g : L.layout.ambient)

theorem project_mark (z : Z) (c : Large (B z)) (x : Atom (B z) c.val) :
    g.val.outer (.inr ⟨⟨z,c⟩,x⟩) =
      .inr ⟨⟨z,c⟩,(readProduct B L g z c).val x⟩ := by
  let b : Key B := ⟨z,c⟩
  let t := (L.restrict b g).val (L.atomEquiv b x)
  exact congrArg Subtype.val ((L.atomEquiv b).apply_symm_apply t).symm

theorem project_value (z : Z) (c : Large (B z)) (x : Atom (B z) c.val) (l : List (Ω z)) :
    recover (B z) l (fill (B z) (readProduct B L g z),1) x.val =
      ((readProduct B L g z c).val x).val := by
  rw [recover_product,plain_atom]
  dsimp only [fill]
  rw [dite_eq_left c.property]

end GI.LogSquared.Coordinates.Native.ExactAction
end
