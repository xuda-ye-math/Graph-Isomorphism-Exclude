module

public import GITheory.Group.Height.Outer.Geck.Diagram.Orbit.Source
public import GITheory.Group.Height.Outer.Geck.Weyl.TwistCharacter
public import GITheory.Group.Height.Outer.Geck.Weyl.Split

@[expose] public section

/-!
# Diagonal action on the orbit parameter

For a fixed diagonal element the absolute characters along a root
orbit are successive field images. Their initial value belongs to
the orbit field, and the action on the entire word is multiplication
by this single value in that field.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
    {b : P.Base} {K : Type*} [Field K] [Finite K] [Fintype ι] [P.IsReduced]
    (c : Coloring b) (D : Diagram b) (σ : RingAut K) (i : b.support) (s : Bool)

theorem fixed_diagonal_twist (d : fixedH D σ) :
    twistDiagonal D σ ⟨d.val,d.property.1⟩ = ⟨d.val,d.property.1⟩ :=
  Subtype.ext (congrArg (fun x : group b K => x.val)
    ((mem_fixedGroup_iff D σ (monomial_le b K d.property.1.1)).mp d.property.2))

theorem fixed_character_pow (d : fixedH D σ) (j : ι) (n : ℕ) :
    (rootCharacter b K ((D.root ^ n) j) ⟨d.val,d.property.1⟩).val =
      (σ ^ n) (rootCharacter b K j ⟨d.val,d.property.1⟩).val := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,RingAut.mul_apply,
      fixed_rootCharacter D σ _ (fixed_diagonal_twist D σ d),← ih]
    rfl

theorem orbitCharacter_mem (d : fixedH D σ) :
    (rootCharacter b K (source i s) ⟨d.val,d.property.1⟩).val ∈ orbitField D σ i := by
  rw [mem_orbitField,← fixed_character_pow D σ d,← orbit_source,orbit_base_card]

def orbitCharacter : fixedH D σ →* (orbitField D σ i)ˣ :=
  MonoidHom.mk' (fun d => Units.mk0 ⟨_,orbitCharacter_mem D σ i s d⟩
    (fun he => (rootCharacter b K (source i s) ⟨d.val,d.property.1⟩).ne_zero
      (congrArg Subtype.val he))) (by
    intro d t
    apply Units.ext
    apply Subtype.ext
    exact congrArg Units.val (map_mul (rootCharacter b K (source i s))
      ⟨d.val,d.property.1⟩ ⟨t.val,t.property.1⟩))

theorem orbitCharacter_val_signed (d : fixedH D σ) :
    (orbitCharacter D σ i s d).val.val =
      (rootCharacter b K (source i s) ⟨d.val,d.property.1⟩).val := rfl

theorem orbitCharacter_val (d : fixedH D σ) :
    (orbitCharacter D σ i false d).val.val =
      (rootCharacter b K i.val ⟨d.val,d.property.1⟩).val := rfl

include c in
theorem simpleOrbit_conj (d : fixedH D σ) (a : orbitField D σ i) :
    d.val * simpleOrbit D σ i s a * d.val⁻¹ =
      simpleOrbit D σ i s ((orbitCharacter D σ i s d).val * a) := by
  let φ := (MulAut.conj d.val).toMonoidHom
  change φ (simpleOrbit D σ i s a) = _
  rw [simpleOrbit,simpleOrbit,orbitProduct.map]
  refine orbitProduct.congr _ _ (fun n _ => ?_)
  have he := (Frame.simple K ((D.base ^ n) i) s).conj_element c
    ⟨d.val,d.property.1⟩ ((σ ^ n) a.val)
  rw [Frame.simple_element,Frame.simple_element,orbit_source,fixed_character_pow D σ d] at he
  rw [Subfield.coe_mul,map_mul,orbitCharacter_val_signed]
  exact he

end GI.Geck.Bruhat

end
