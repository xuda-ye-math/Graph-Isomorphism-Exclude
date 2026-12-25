module

public import GIReduce.LogSquared.Coordinates.OrbitTable
public import GIReduce.LogSquared.Coordinates.SlotModel

@[expose] public section

/-!
# Combining the unrestricted shift on the branch with the retained readings
-/

namespace GI.LogSquared.Coordinates

noncomputable section

open Equiv GI.Vector.Source.Atoms GI.Vector.Coordinates GI.Vector.Coordinates.SlotOrbit
namespace WholeShift

variable {F H I S G Z : Type} [Field F] [Group H] [Group G] [Fintype S] [DecidableEq S]
    {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (M : TensorMotion F W H) {π : H →* Perm S} (O : SlotOrbit π) (ι : S → I)
    (hπ : ∀ g x, M.π g (ι x) = ι (π g x))
    (small : I → Prop) [DecidablePred small] (e : Subtype small ≃ S)
    (he : ∀ x : Subtype small, ι (e x) = x.val)

variable [Fintype Z] [DecidableEq Z] {Ω : Z → Type}
    [∀ z, DecidableEq (Ω z)] [∀ z, Fintype (Ω z)] (B : ∀ z, Fin 4 → Finset (Ω z))
    (groups : O.Rep → Subgroup G)
    (q : ∀ j, Fix π (O.embed j) →* groups j)
    (R : ∀ j, Normalized F (groups j) (W (ι (O.embed j))))
    (Q : ∀ x, ¬small x → Normalized F (∀ z, Product (B z)) (W x))


variable (a : ∀ b, H →* alternatingGroup (LetterType B b)) (lines : I → Prop)

theorem matches_all (hr : Stationary M O ι q R) (g : H)
    (hl : ∀ x, lines x → lines (M.π g x))
    (hp : ∀ x (hx : ¬small x), ¬lines x → ∃ c : Fˣ, ∀ v,
      M.move g v x = (c : F) • (Q x hx).act
        (readProduct B (O.table B groups) ((O.shift B groups q).actual a g)) (v x)) :
    (tensor M O ι hπ small e he B groups R Q).Matches lines
      ((O.shift B groups q).actual a g) (M.π g) (M.lift g) := by
  let K : Subgroup H := ⊤
  exact ⟨hl,moving M O ι hπ small e he B groups q R Q K
    (fun b => (a b).comp K.subtype) hr ⟨g,trivial⟩,hp⟩

end WholeShift
end

end GI.LogSquared.Coordinates

