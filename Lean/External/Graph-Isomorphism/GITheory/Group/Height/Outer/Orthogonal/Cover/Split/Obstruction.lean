module

public import GITheory.Group.Height.Outer.Orthogonal.Cover.Split.Actions
public import GITheory.Group.Simple.Factors

@[expose] public section

/-!
# The two commuting factors exclude a nonabelian simple central image

Every conjugate of a left multiplication in the derived group is still
a left multiplication. It therefore commutes with a fixed right
multiplication. Both operations can be chosen noncentral. In a simple
perfect image the normal core of the centralizer yields a contradiction.
-/

namespace GI.Height.OuterBudget.Quad.Split

open Matrix Subgroup

variable {F : Type*} [Field F]

theorem conjugate_left (g l : derived F) {a : M F} (hl : ∀ x, l.val x = a * x) (x : M F) :
    (g*l*g⁻¹).val x = (g.val a * (g.val 1).adjugate) * x := by
  change g.val (l.val (g.val.symm x)) = _
  rw [hl,derived_product,g.val.apply_symm_apply]

theorem elementary_ne : up (1 : F) * down 1 ≠ down 1 * up 1 := by
  intro h
  have he := congrArg (fun a : M F => a 0 0) h
  simp [up,down] at he

theorem commuting_pair [Finite F] (hf : 3 ≤ Nat.card F) :
    ∃ l r : derived F, l ∉ center (derived F) ∧ r ∉ center (derived F) ∧
      ∀ g : derived F, (g*l*g⁻¹)*r = r*(g*l*g⁻¹) := by
  obtain ⟨⟨l,hl⟩,⟨m,hm⟩⟩ := left_pair hf
  obtain ⟨r,hr⟩ := right_action hl
  obtain ⟨s,hs⟩ := right_action hm
  refine ⟨l,r,?_,?_,fun g => ?_⟩
  · intro h
    have he := congrArg (fun k : derived F => k.val 1) (mem_center_iff.mp h m)
    change m.val (l.val 1) = l.val (m.val 1) at he
    rw [hl,hm,hm,hl,mul_one,mul_one] at he
    exact elementary_ne he.symm
  · intro h
    have he := congrArg (fun k : derived F => k.val 1) (mem_center_iff.mp h s)
    change s.val (r.val 1) = r.val (s.val 1) at he
    rw [hr,hs,hs,hr,one_mul,one_mul,← transpose_mul,← transpose_mul] at he
    exact elementary_ne (transpose_injective he.symm)
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change (g*l*g⁻¹).val (r.val x) = r.val ((g*l*g⁻¹).val x)
  rw [conjugate_left g l hl,hr,hr,conjugate_left g l hl]
  exact (Matrix.mul_assoc _ _ _).symm

theorem obstruction [Finite F] (hf : 3 ≤ Nat.card F)
    {T : Type*} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (q : derived F →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ center (derived F)) : False := by
  obtain ⟨l,r,hl,hr,hc⟩ := commuting_pair hf
  let C := centralizer ({q r} : Set T)
  have hw : q l ∈ C.normalCore := by
    intro x
    obtain ⟨g,rfl⟩ := hq x
    apply mem_centralizer_singleton_iff.mpr
    rw [commute_iff_eq,← map_inv,← map_mul,← map_mul,← map_mul,← map_mul,hc]
  have hn : C.normalCore ≠ ⊥ := by
    intro h
    rw [h,mem_bot] at hw
    exact hl (hk hw)
  have ht := (normalCore_normal C).eq_bot_or_eq_top.resolve_left hn
  have he : q r ∈ center T := by
    apply mem_center_iff.mpr
    intro x
    exact mem_centralizer_singleton_iff.mp (C.normalCore_le (ht.symm ▸ mem_top x))
  rw [Simple.center_bot,mem_bot] at he
  exact hr (hk he)

end GI.Height.OuterBudget.Quad.Split
