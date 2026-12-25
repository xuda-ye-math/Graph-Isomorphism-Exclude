module

public import GITheory.Group.Linear.Local

@[expose] public section

/-!
# Transport between summands of an irreducible linear action
-/

namespace GI.Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {H : Subgroup (V ≃ₗ[K] V)}

def orbit (H : Subgroup (V ≃ₗ[K] V)) (x : V) : Set V := {y | ∃ g : H, g.val x = y}

theorem orbit_self (H : Subgroup (V ≃ₗ[K] V)) (x : V) : x ∈ orbit H x := ⟨1,rfl⟩

theorem Irreducible.orbit_span (h : Irreducible H.subtype) {x : V} (hx : x ≠ 0) :
    Submodule.span K (orbit H x) = ⊤ := by
  apply (h.invariant _ ?_).resolve_left
  · intro he
    have ht : x ∈ Submodule.span K (orbit H x) := Submodule.subset_span (orbit_self H x)
    rw [he,Submodule.mem_bot] at ht
    exact hx ht
  intro g y hy
  have hl : Submodule.span K (orbit H x) ≤
      (Submodule.span K (orbit H x)).comap g.val.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact Submodule.subset_span (show g.val (k.val x) ∈ orbit H x from ⟨g*k,rfl⟩)
  exact hl hy

namespace Blocks

variable {t : ℕ} (B : Blocks H t)

theorem transitive (h : Irreducible H.subtype) (i j : Fin t) :
    ∃ g : H, B.perm g i = j := by
  have := B.nontrivial i
  have := B.nontrivial j
  obtain ⟨x,hx⟩ := exists_ne (0 : B.space i)
  obtain ⟨y,hy⟩ := exists_ne (0 : B.space j)
  by_contra! hn
  have hl : Submodule.span K (orbit H x.val) ≤ LinearMap.ker (B.project j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact B.project_other (hn g).symm ⟨_,B.move g i x⟩
  rw [h.orbit_span (show x.val ≠ 0 from fun he => hx (Subtype.ext he))] at hl
  exact hy ((B.project_self j y).symm.trans (hl Submodule.mem_top))

variable {i j : Fin t}

def transport (g : H) (he : B.perm g i = j) : B.space i ≃ₗ[K] B.space j where
  toFun x := ⟨_,he ▸ B.move g i x⟩
  invFun x := ⟨_,by
    have h := B.move g⁻¹ j x
    rwa [map_inv,Equiv.Perm.inv_eq_iff_eq.mpr he.symm] at h⟩
  left_inv x := Subtype.ext (g.val.symm_apply_apply x.val)
  right_inv x := Subtype.ext (g.val.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add g.val x.val y.val)
  map_smul' a x := Subtype.ext (map_smul g.val a x.val)

theorem card_eq (h : Irreducible H.subtype) (i j : Fin t) :
    Nat.card (B.space i) = Nat.card (B.space j) := by
  obtain ⟨g,he⟩ := B.transitive h i j
  exact Nat.card_congr (B.transport g he).toEquiv

def transfer (g : H) (he : B.perm g i = j) :
    (B.restrict i).range → (B.restrict j).range := fun f =>
  let e := B.transport g he
  ⟨(e.symm.trans f.val).trans e,by
    obtain ⟨a,ha⟩ := f.property
    have hm : g*a.val*g⁻¹ ∈ B.fixer j := by
      change B.perm (g*a.val*g⁻¹) j = j
      rw [map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,
        Equiv.Perm.inv_eq_iff_eq.mpr he.symm,Equiv.Perm.mul_apply,
        show B.perm a.val i = i from a.property,he]
    exact ⟨⟨_,hm⟩,by rw [← ha]; exact LinearEquiv.ext fun _ => rfl⟩⟩

theorem transfer_injective (g : H) (he : B.perm g i = j) :
    Function.Injective (B.transfer g he) := by
  intro f a h
  let e := B.transport g he
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  have hx := DFunLike.congr_fun (congrArg Subtype.val h) (e x)
  change e (f.val (e.symm (e x))) = e (a.val (e.symm (e x))) at hx
  rw [LinearEquiv.symm_apply_apply] at hx
  exact e.injective hx

theorem local_le [Finite V] (h : Irreducible H.subtype) (i j : Fin t) :
    Nat.card (B.restrict i).range ≤ Nat.card (B.restrict j).range := by
  obtain ⟨g,he⟩ := B.transitive h i j
  exact Nat.card_le_card_of_injective _ (B.transfer_injective g he)

end Blocks
end GI.Linear
