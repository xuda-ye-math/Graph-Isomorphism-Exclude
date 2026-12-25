module

public import GITheory.Group.Abelian.PrimitiveOrder

@[expose] public section

/-!
# Automorphisms trivial on the center and central quotient

Such an automorphism determines a character of the central quotient
with values in the center. Whenever the center embeds into a domain,
linear independence of characters bounds the number of these
automorphisms by the order of the central quotient.
-/

namespace GI.Linear.Aut

open Subgroup

variable (G : Type*) [Group G]

def restrict : MulAut G →* MulAut (center G) where
  toFun e := (e.subgroupMap (center G)).trans
    (MulEquiv.subgroupCongr (characteristic_iff_map_eq.mp inferInstance e))
  map_one' := MulEquiv.ext fun _ => rfl
  map_mul' _ _ := MulEquiv.ext fun _ => rfl

def project : MulAut G →* MulAut (G ⧸ center G) where
  toFun e := QuotientGroup.congr _ _ e (characteristic_iff_map_eq.mp inferInstance e)
  map_one' := MulEquiv.ext fun x => QuotientGroup.induction_on x (fun _ => rfl)
  map_mul' _ _ := MulEquiv.ext fun x => QuotientGroup.induction_on x (fun _ => rfl)

def pair := (restrict G).prod (project G)

variable {G} (f : (pair G).ker)

theorem fixed {x : G} (hx : x ∈ center G) : f.val x = x := by
  have he : restrict G f.val = 1 := congrArg Prod.fst (MonoidHom.mem_ker.mp f.property)
  exact congrArg (fun e : MulAut (center G) => (e ⟨x,hx⟩).val) he

theorem central (x : G) : f.val x / x ∈ center G := by
  have he : project G f.val = 1 := congrArg Prod.snd (MonoidHom.mem_ker.mp f.property)
  apply QuotientGroup.eq_iff_div_mem.mp
  exact congrArg (fun e : MulAut (G ⧸ center G) => e x) he

def delta : G →* center G where
  toFun x := ⟨f.val x / x,central f x⟩
  map_one' := Subtype.ext (by change f.val 1 / 1 = 1; rw [map_one,div_self'])
  map_mul' x y := by
    apply Subtype.ext
    change f.val (x*y) / (x*y) = (f.val x / x) * (f.val y / y)
    have hc := mem_center_iff.mp (central f y) x⁻¹
    rw [map_mul,div_eq_mul_inv,mul_inv_rev,← mul_assoc,mul_assoc (f.val x) (f.val y),
      ← div_eq_mul_inv (f.val y),div_eq_mul_inv (f.val x),mul_assoc (f.val x) x⁻¹,hc,mul_assoc]

def character : (G ⧸ center G) →* center G :=
  QuotientGroup.lift (center G) (delta f) (by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    exact Subtype.ext ((congrArg (fun z => z / x) (fixed f hx)).trans (div_self' x)))

theorem character_injective : Function.Injective (character (G := G)) := by
  intro f g he
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  have hx : f.val x / x = g.val x / x :=
    congrArg (fun c : (G ⧸ center G) →* center G => (c x).val) he
  exact div_left_injective hx

variable (G) [Finite G] {R : Type*} [CommRing R] [IsDomain R]

theorem ker_card (φ : center G →* R) (hi : Function.Injective φ) :
    Nat.card (pair G).ker ≤ Nat.card (G ⧸ center G) := by
  let _ := Fintype.ofFinite (pair G).ker
  let _ := Fintype.ofFinite (G ⧸ center G)
  have hj : Function.Injective (fun f : (pair G).ker => φ.comp (character f)) := by
    intro f g he
    apply character_injective
    exact MonoidHom.ext fun x => hi (DFunLike.congr_fun he x)
  have h := ((linearIndependent_monoidHom (G ⧸ center G) R).comp _ hj).fintype_card_le_finrank
  rw [Module.finrank_pi] at h
  rwa [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]

end GI.Linear.Aut
