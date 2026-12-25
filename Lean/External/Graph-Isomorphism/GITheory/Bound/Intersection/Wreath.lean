module

public import GITheory.Group.Composition
public import GITheory.Table.Product
public import Mathlib.Data.Finite.Perm

@[expose] public section

/-!
# G3 and I4. Permutational wreath products

Write the local maps before the outer permutation. With Mathlib's permutation
multiplication, a point at block `i` moves to `π⁻¹ i` under the right action.
Both projections of a product of local groups retain the same outer permutation.
-/

namespace GI

@[ext] structure Wreath (G I : Type*) where
  base : I → G
  outer : Equiv.Perm I

namespace Wreath

variable {G H I X : Type*} [Group G] [Group H]

instance : Mul (Wreath G I) where
  mul x y := ⟨fun i => x.base i * y.base (x.outer⁻¹ i), x.outer * y.outer⟩

instance : One (Wreath G I) where
  one := ⟨fun _ => 1, 1⟩

instance : Inv (Wreath G I) where
  inv x := ⟨fun i => (x.base (x.outer i))⁻¹, x.outer⁻¹⟩

@[simp] theorem mul_base (x y : Wreath G I) (i : I) :
    (x * y).base i = x.base i * y.base (x.outer⁻¹ i) := rfl

@[simp] theorem mul_outer (x y : Wreath G I) : (x * y).outer = x.outer * y.outer := rfl

@[simp] theorem one_base (i : I) : (1 : Wreath G I).base i = 1 := rfl

@[simp] theorem one_outer : (1 : Wreath G I).outer = 1 := rfl

@[simp] theorem inv_base (x : Wreath G I) (i : I) :
    x⁻¹.base i = (x.base (x.outer i))⁻¹ := rfl

@[simp] theorem inv_outer (x : Wreath G I) : x⁻¹.outer = x.outer⁻¹ := rfl

instance : Group (Wreath G I) where
  mul_assoc x y z := by ext <;> simp [mul_assoc]
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by ext <;> simp

def asPair (G I : Type*) : Wreath G I ≃ (I → G) × Equiv.Perm I where
  toFun x := (x.base, x.outer)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite I] [Finite G] : Finite (Wreath G I) :=
  Finite.of_injective (asPair G I) (asPair G I).injective

theorem card (G I : Type*) [Finite I] :
    Nat.card (Wreath G I) = Nat.card G ^ Nat.card I * (Nat.card I).factorial := by
  rw [Nat.card_congr (asPair G I), Nat.card_prod, Nat.card_fun, Nat.card_perm]

def projection (G I : Type*) [Group G] : Wreath G I →* Equiv.Perm I where
  toFun x := x.outer
  map_one' := rfl
  map_mul' _ _ := rfl

def onKernel (G I : Type*) [Group G] : (projection G I).ker →* (I → G) where
  toFun x := x.val.base
  map_one' := rfl
  map_mul' x y := by
    have he : x.val.outer = 1 := x.property
    funext i
    change (x.val * y.val).base i = x.val.base i * y.val.base i
    simp [he]

theorem onKernel_bijective : Function.Bijective (onKernel G I) := by
  constructor
  · intro x y e
    exact Subtype.ext (Wreath.ext e
      ((show x.val.outer = 1 from x.property).trans (show y.val.outer = 1 from y.property).symm))
  · exact fun f => ⟨⟨⟨f, 1⟩, rfl⟩, rfl⟩

theorem gammaHat [Finite I] {d : ℕ} (hG : GammaHat d G) (hI : Nat.card I ≤ d) :
    GammaHat d (Wreath G I) := by
  apply GammaHat.extension (projection G I)
  · exact GammaHat.of_injective (onKernel G I) onKernel_bijective.1
      (GammaHat.pi (A := fun _ : I => G) (fun _ => hG))
  · let := Fintype.ofFinite I
    exact GammaHat.perm (by simpa [Nat.card_eq_fintype_card] using hI)

theorem product_class {d : ℕ} (hG : GammaHat d G) (hH : GammaHat d H) :
    GammaHat d (G × H) := by
  apply GammaHat.extension (MonoidHom.fst G H) _ hG
  apply GammaHat.of_injective ((MonoidHom.snd G H).comp (MonoidHom.fst G H).ker.subtype) _ hH
  intro x y e
  exact Subtype.ext (Prod.ext ((show x.val.1 = 1 from x.property).trans
    (show y.val.1 = 1 from y.property).symm) e)

/-- Apply a local homomorphism simultaneously on all blocks. -/
def map (I : Type*) (f : G →* H) : Wreath G I →* Wreath H I where
  toFun x := ⟨f ∘ x.base, x.outer⟩
  map_one' := Wreath.ext (funext fun _ => map_one f) rfl
  map_mul' _ _ := Wreath.ext (funext fun _ => map_mul f _ _) rfl

theorem map_surjective (f : G →* H) (hf : Function.Surjective f) :
    Function.Surjective (map I f) := by
  intro x
  choose g hg using fun i => hf (x.base i)
  exact ⟨⟨g, x.outer⟩, Wreath.ext (funext hg) rfl⟩

theorem map_kernel (f : G →* H) (x : Wreath G I) :
    x ∈ (map I f).ker ↔ (∀ i, x.base i ∈ f.ker) ∧ x.outer = 1 := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun h => ⟨congrFun (congrArg Wreath.base h), congrArg Wreath.outer h⟩,
    fun h => Wreath.ext (funext h.1) h.2⟩

/-- Projections agree on the outer permutation and determine every local pair. -/
theorem projections_injective :
    Function.Injective ((map I (MonoidHom.fst G H)).prod (map I (MonoidHom.snd G H))) := by
  intro x y h
  have hl : map I (MonoidHom.fst G H) x = map I (MonoidHom.fst G H) y := congrArg Prod.fst h
  have hr : map I (MonoidHom.snd G H) x = map I (MonoidHom.snd G H) y := congrArg Prod.snd h
  have ht := congrArg Wreath.outer hl
  exact Wreath.ext (funext fun i => Prod.ext (congrFun (congrArg Wreath.base hl) i)
    (congrFun (congrArg Wreath.base hr) i)) ht

theorem same_outer (x : Wreath (G × H) I) :
    (map I (MonoidHom.fst G H) x).outer = (map I (MonoidHom.snd G H) x).outer := rfl

/-- The imprimitive right action on the disjoint union of copies of `X`. -/
def action (I : Type*) (ρ : RightAction G X) : RightAction (Wreath G I) (I × X) where
  act p x := (x.outer⁻¹ p.1, ρ.act p.2 (x.base p.1))
  act_one p := by simp
  act_mul p x y := by simp [ρ.act_mul]

/-- Keep separate block points so the representation remains faithful even if
the local domain is empty. -/
def faithful (I : Type*) (ρ : G →* Equiv.Perm X) :
    Wreath G I →* Equiv.Perm (I ⊕ (I × X)) :=
  (Equiv.Perm.sumCongrHom _ _).comp
    ((projection G I).prod (action I (RightAction.ofPerm ρ)).toPerm)

theorem faithful_injective (ρ : G →* Equiv.Perm X) (hρ : Function.Injective ρ) :
    Function.Injective (faithful I ρ) := by
  intro x y he
  have e := Equiv.Perm.sumCongrHom_injective he
  have htop : x.outer = y.outer := congrArg Prod.fst e
  let a := action I (RightAction.ofPerm ρ)
  have ha : a.toPerm x = a.toPerm y := congrArg Prod.snd e
  apply Wreath.ext _ htop
  funext i
  apply hρ
  apply inv_inj.mp
  apply Equiv.Perm.ext
  intro t
  have ht : a.act (i, t) x = a.act (i, t) y := by
    rw [← a.inv_toPerm_apply, ← a.inv_toPerm_apply, ha]
  exact congrArg Prod.snd ht

theorem faithful_degree (I X : Type*) [Finite I] [Finite X] :
    Nat.card (I ⊕ (I × X)) = Nat.card I * (Nat.card X + 1) := by
  rw [Nat.card_sum, Nat.card_prod, Nat.mul_succ, Nat.add_comm]

end Wreath

end GI
