module

public import GIReduce.LogSquared.Coordinates.FrameColumn
public import GIReduce.LogSquared.Coordinates.OrbitTable

@[expose] public section

/-! # Read an orbit step in the original local group -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.FrameScale

open Equiv GI.Vector.Coordinates GI.Vector.Source.Atoms Module

variable {F H I S Z : Type} [Field F] [Group H] [Fintype S] [DecidableEq S]
    {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (M : TensorMotion F W H) {π : H →* Perm S} (O : SlotOrbit π) (ι : S → I)
    (hπ : ∀ g x, M.π g (ι x) = ι (π g x))
    (small : I → Prop) [DecidablePred small] (e : Subtype small ≃ S)
    (he : ∀ x : Subtype small, ι (e x) = x.val)
    [Fintype Z] [DecidableEq Z] {Ω : Z → Type}
    [∀ z, DecidableEq (Ω z)] [∀ z, Fintype (Ω z)] (B : ∀ z, Fin 4 → Finset (Ω z))
    (A : S → Type) [∀ x, Group (A x)]
    (R : ∀ x, Normalized F (A x) (W (ι x)))
    (Q : ∀ x, ¬small x → Normalized F (∀ z, Product (B z)) (W x))
    (C : ∀ i, Σ m : ℕ, Basis (Fin m) F (W i))

local notation "L₀" => O.table B (OrbitTable.groups O A)
local notation "R₀" => LocalProduct.action (fun j : O.Rep => A (O.embed j)) (fun j => R (O.embed j))
local notation "D₀" => SlotOrbit.tensor M O ι hπ small e he B (OrbitTable.groups O A) R₀ Q

theorem orbit_column (g : (L₀).layout.ambient) (x : Subtype small)
    (a : A (O.embed (O.kind (e x))))
    (ha : g.val.base (g.val.outer (.inl (e x))) = OrbitTable.insert O A (O.kind (e x)) a)
    (s : Fin (C (ι (O.embed (O.kind (e (sourceSlot D₀ g x)))))).1) :
    ∃ t : Fin (C (ι (O.embed (O.kind (e x))))).1, t.val = s.val ∧
      localStep D₀ g x ((C (ι (O.embed (O.kind (e (sourceSlot D₀ g x)))))).2 s) =
        (R (O.embed (O.kind (e x)))).act a ((C (ι (O.embed (O.kind (e x))))).2 t) := by
  obtain ⟨t,ht,k⟩ := row_column L₀ R₀ (fun j => C (ι (O.embed j))) g (e x)
    (e (sourceSlot D₀ g x)) (source_row D₀ g x)
    (OrbitTable.equivalence O A (O.kind (e x)) a) ha s
  refine ⟨t,ht,k.trans ?_⟩
  change (R _).act ((OrbitTable.equivalence O A _).symm (OrbitTable.equivalence O A _ a)) _ = _
  rw [MulEquiv.symm_apply_apply]
  rfl

end GI.LogSquared.Coordinates.FrameScale
end
