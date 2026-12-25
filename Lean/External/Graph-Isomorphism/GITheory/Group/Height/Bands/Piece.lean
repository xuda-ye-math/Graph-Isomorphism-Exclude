module

public import GITheory.Group.Height.Endpoints
public import GITheory.Group.Height.Bands.Perfect

@[expose] public section

/-!
# Transporting the three scheduled parts

Use an optional Boolean to index the three parts of a witness.
The absent Boolean indexes the center, false the first nonabelian
part, and true the alternating part processed in the second stage.
-/

namespace GI.Height

open Function Subgroup

variable {G H : Type} [Group G] [Group H]

def piece (G : Type) [Group G] : Option Bool → Subgroup G
  | none => center G
  | some b => band G b

instance piece_characteristic (G : Type) [Group G] (j : Option Bool) :
    (piece G j).Characteristic := by
  cases j <;> simp only [piece] <;> infer_instance

theorem piece_equiv (e : G ≃* H) (j : Option Bool) :
    (piece G j).map e.toMonoidHom = piece H j := by
  cases j with
  | some b => exact band_equiv e b
  | none =>
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      apply mem_center_iff.mpr
      intro y
      obtain ⟨z,rfl⟩ := e.surjective y
      change e z * e x = e x * e z
      rw [← map_mul,← map_mul,mem_center_iff.mp hx z]
    intro y hy
    refine ⟨e.symm y,mem_center_iff.mpr ?_,e.apply_symm_apply _⟩
    intro x
    apply e.injective
    rw [map_mul,map_mul,e.apply_symm_apply,mem_center_iff.mp hy]

theorem Layer.mem_piece (h : Layer G) (j : Option Bool) (x : G) :
    x ∈ piece G j ↔ (j.isSome → x ∈ commutator G) ∧
      ∀ (T : Type) [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
        (p : G →* T), Surjective p → some (late T) ≠ j → p x = 1 := by
  cases j with
  | none => simp only [piece,h.center_iff,Option.isSome_none,Bool.false_eq_true,false_implies,
      true_and,ne_eq,reduceCtorEq,not_false_eq_true,true_implies]
  | some b =>
    simp only [Option.isSome_some,true_implies,ne_eq,Option.some.injEq]
    rfl

variable [Finite G] [Finite H]

noncomputable def terminal (G : Type) [Group G] [Finite G] := residual (height G - 1) G

instance terminal_normal (G : Type) [Group G] [Finite G] : (terminal G).Normal :=
  residual.normal _ _

theorem terminal_layer (G : Type) [Group G] [Finite G] : Layer (terminal G) := by
  cases subsingleton_or_nontrivial G with
  | inl h => exact Layer.abelian _
  | inr h => exact (residual.last G).2.2.1.1

noncomputable def part (G : Type) [Group G] [Finite G] (j : Option Bool) : Subgroup G :=
  (piece (terminal G) j).map (terminal G).subtype

theorem part_le (G : Type) [Group G] [Finite G] (j : Option Bool) : part G j ≤ terminal G :=
  map_subtype_le _

theorem terminal_equiv (e : G ≃* H) : (terminal G).map e.toMonoidHom = terminal H := by
  rw [terminal,terminal,residual.map e.toMonoidHom e.surjective,height.congr e]

theorem part_equiv (e : G ≃* H) (j : Option Bool) :
    (part G j).map e.toMonoidHom = part H j := by
  let f := ((terminal G).equivMapOfInjective e.toMonoidHom e.injective).trans
    (MulEquiv.subgroupCongr (terminal_equiv e))
  rw [part,part,← piece_equiv f,Subgroup.map_map,Subgroup.map_map]
  rfl

instance part_characteristic (G : Type) [Group G] [Finite G] (j : Option Bool) :
    (part G j).Characteristic :=
  characteristic_iff_map_eq.mpr fun e => part_equiv e j

end GI.Height

