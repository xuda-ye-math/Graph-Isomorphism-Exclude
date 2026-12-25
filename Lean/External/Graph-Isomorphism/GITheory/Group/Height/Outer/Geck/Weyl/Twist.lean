module

public import GITheory.Group.Height.Outer.Geck.Weyl.Change
public import GITheory.Group.Height.Outer.Geck.Weyl.TwistWord

@[expose] public section

/-!
# Semilinear action of diagram twists on root coordinates

Transporting a frame along the twist makes its coefficient transform
by exactly the given field automorphism. Changing to the designated
frame introduces a constant nonzero multiplier.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] {j : ι}

variable [Finite K] (D : Diagram b) (τ : K ≃+* K)

omit [Fintype ι] [P.IsReduced] [Finite K] in
theorem twist_source (i : b.support) (minus : Bool) :
    source (D.base i) minus = D.root (source i minus) := by
  cases minus
  · rfl
  exact D.reflect i i

theorem twist_simpleElement (i : b.support) (minus : Bool) (a : K) :
    D.twist τ ⟨_,simpleElement_mem i minus a⟩ =
      ⟨_,simpleElement_mem (D.base i) minus (τ a)⟩ := by
  cases minus
  · exact D.twist_positive τ i a
  exact D.twist_negative τ i a

def Frame.twisted (C : Frame b K j) : Frame b K (D.root j) where
  i := D.base C.i
  minus := C.minus
  g := twistMonomial D τ C.g
  hit := by rw [twist_source,twist_weylPerm,C.hit]

theorem twist_frame (C : Frame b K j) (a : K) :
    D.twist τ ⟨_,C.element_mem a⟩ = ⟨_,(C.twisted D τ).element_mem (τ a)⟩ := by
  let g : group b K := ⟨C.g.val,monomial_le b K C.g.property⟩
  change D.twist τ (g * ⟨_,simpleElement_mem C.i C.minus a⟩ * g⁻¹) = _
  rw [map_mul,map_mul,map_inv,twist_simpleElement]
  rfl

theorem twist_element_to (C : Frame b K j) (E : Frame b K (D.root j)) :
    ∃ r : K, r ≠ 0 ∧ ∀ a, (D.twist τ ⟨C.element a,C.element_mem a⟩).val =
      E.element (r * τ a) := by
  obtain ⟨r,hr,he⟩ := (C.twisted D τ).change_scalar E
  refine ⟨r,hr,fun a => ?_⟩
  rw [twist_frame]
  exact he (τ a)

theorem twist_element (C : Frame b K j) :
    ∃ r : K, r ≠ 0 ∧ ∀ a, (D.twist τ ⟨C.element a,C.element_mem a⟩).val =
      (frame b K (D.root j)).element (r * τ a) :=
  twist_element_to D τ C (frame b K (D.root j))

theorem twist_root_to (C : Frame b K j) (E : Frame b K (D.root j)) :
    (C.root.subgroupOf (group b K)).map (D.twist τ).toMonoidHom =
      E.root.subgroupOf (group b K) := by
  rw [← (C.twisted D τ).root_eq E]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,ha⟩ := (C.mem_root y.val).mp hy
    have he : y = ⟨_,C.element_mem a⟩ := Subtype.ext ha.symm
    change (D.twist τ y).val ∈ (C.twisted D τ).root
    rw [he,twist_frame]
    exact ⟨τ a,rfl⟩
  intro hx
  obtain ⟨a,ha⟩ := ((C.twisted D τ).mem_root x.val).mp hx
  obtain ⟨a,rfl⟩ := τ.surjective a
  refine ⟨⟨_,C.element_mem a⟩,⟨a,rfl⟩,?_⟩
  exact (twist_frame D τ C a).trans (Subtype.ext ha)

theorem twist_root (C : Frame b K j) :
    (C.root.subgroupOf (group b K)).map (D.twist τ).toMonoidHom =
      (frame b K (D.root j)).root.subgroupOf (group b K) :=
  twist_root_to D τ C (frame b K (D.root j))

end GI.Geck.Bruhat
end
