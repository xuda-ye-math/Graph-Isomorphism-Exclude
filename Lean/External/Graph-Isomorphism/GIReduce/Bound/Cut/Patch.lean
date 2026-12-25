module

public import GIReduce.Bound.Cut.Terminal
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

/-!
# Independent copies of the block kernel

Enlarge the ambient permutation group by letting distinct terminal blocks use
different elements of the old kernel. The enlarged group's elements factor
as an independent assignment followed by one original group element.
-/

namespace GI.Faithful.Terminal

open GI.Bound

variable {d : ℕ} {x : Input d} {p : Monomial} (t : Terminal x p)

abbrev K := t.action.toPerm.ker

theorem forward (g : x.cover.group) (i : Fin x.degree) :
    t.cell (g.val i) = t.action.toPerm g (t.cell i) := by
  simpa only [RightAction.ofPerm_act, map_inv, inv_inv, RightAction.toPerm_apply,
    Subgroup.subtype_apply] using t.equivariant i g⁻¹

theorem fixed (g : t.K) (i : Fin x.degree) :
    t.cell (g.val.val i) = t.cell i := by
  have h : t.action.toPerm g.val = 1 := g.property
  rw [t.forward, h, Equiv.Perm.one_apply]

def applyAt (f : Fin t.m → t.K) (i : Fin x.degree) :=
  (f (t.cell i)).val.val i

theorem same (f : Fin t.m → t.K) (i : Fin x.degree) :
    t.cell (t.applyAt f i) = t.cell i := t.fixed _ i

theorem applyAt_one (i : Fin x.degree) : t.applyAt 1 i = i := rfl

theorem applyAt_mul (f h : Fin t.m → t.K) (i : Fin x.degree) :
    t.applyAt (f * h) i = t.applyAt f (t.applyAt h i) := by
  change _ = (f (t.cell (t.applyAt h i))).val.val (t.applyAt h i)
  rw [t.same]
  rfl

def patch : (Fin t.m → t.K) →* Equiv.Perm (Fin x.degree) where
  toFun f :=
    { toFun := t.applyAt f
      invFun := t.applyAt f⁻¹
      left_inv := fun i => by rw [← t.applyAt_mul, inv_mul_cancel, t.applyAt_one]
      right_inv := fun i => by rw [← t.applyAt_mul, mul_inv_cancel, t.applyAt_one] }
  map_one' := Equiv.ext (t.applyAt_one)
  map_mul' f h := Equiv.ext (t.applyAt_mul f h)

theorem patch_apply (f : Fin t.m → t.K) (i : Fin x.degree) :
    t.patch f i = (f (t.cell i)).val.val i := rfl

theorem whole (g : t.K) : t.patch (fun _ => g) = g.val.val :=
  Equiv.ext fun _ => rfl

def transport (g : x.cover.group) (f : Fin t.m → t.K) (a : Fin t.m) : t.K :=
  MulAut.conjNormal g (f ((t.action.toPerm g)⁻¹ a))

theorem conjugate (g : x.cover.group) (f : Fin t.m → t.K) :
    g.val * t.patch f * g.val⁻¹ = t.patch (t.transport g f) := by
  ext i
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, t.patch_apply, t.patch_apply,
    ← Subgroup.coe_inv, t.forward, map_inv]
  rfl

theorem normalizes : x.cover.group ≤ Subgroup.normalizer (t.patch.range : Set _) := by
  rintro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨_, (t.conjugate ⟨g,hg⟩ f).symm⟩
  · rintro ⟨f, hf⟩
    refine ⟨_, (t.conjugate (⟨g,hg⟩ : x.cover.group)⁻¹ f).symm.trans ?_⟩
    simp only [Subgroup.coe_inv, inv_inv, hf, inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one]

def extended := t.patch.range ⊔ x.cover.group

theorem factors (e : t.extended) :
    ∃ (f : Fin t.m → t.K) (g : x.cover.group), e.val = t.patch f * g.val := by
  have he : e.val ∈ (↑(t.patch.range ⊔ x.cover.group) : Set _) := e.property
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ t.normalizes] at he
  obtain ⟨_, ⟨f,rfl⟩,g,hg,rfl'⟩ := he
  exact ⟨f, ⟨g,hg⟩, rfl'.symm⟩

end GI.Faithful.Terminal
