module

public import GIReduce.Table.Fixed.Image
public import GIReduce.Table.Fixed.Primitive

@[expose] public section

/-!
# Pricing a chief-series provider on the faithful image

Mapping the input generators and pulling each endpoint list back are
charged once. The number and size of the intersection requests and the
permitted auxiliary degree are unchanged.
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.Bound

variable {H : Type} [Group H] {d k s : ℕ} {r : Rates}

def supplement (r : Rates) (a : Monomial) : Rates :=
  {r with localPrice := {r.localPrice with work := r.localPrice.work.plus a}}

def Merge.widen (M : Merge r d) (a : Monomial) : Merge (supplement r a) d where
  call := @M.call

theorem Merge.correct_widen (M : Merge r d) (a : Monomial) (hc : M.Correct) :
    (M.widen a).Correct := hc

theorem Merge.priced_widen (M : Merge r d) (a : Monomial) (hp : M.Priced) :
    (M.widen a).Priced := by
  intro G H _ _ s n R S t B U _ _ A hn ρ hb x u c f hsize hshort hsmall
  have h := hp S t A hn ρ hb x u c f hsize hshort hsmall
  have hN := le_trans (by decide : 2 ≤ 16) (t.min_measure R)
  have he := Monomial.plus_eval r.localPrice.work a (Scales.mk d).P_pos hN
  exact Charges.raise h ((Nat.le_add_right _ _).trans he) le_rfl le_rfl

namespace ImageTask

variable (x : ImageTask d k)

theorem depth (c : Chain x.P x.b ⊥) : c.depth ≤ x.b ^ 2 := by
  have h := card_le_degree_pow (RightAction.ofPerm x.P.subtype) (by
    rw [RightAction.toPerm_ofPerm]; exact x.P.subtype_injective)
  rw [Nat.card_fin, ← Nat.pow_two] at h
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact le_trans (Nat.le_mul_of_pos_left _ Nat.card_pos) (c.length_bound.trans h)

end ImageTask

namespace Task

variable (x : Task d k s H) (D : Chain x.image.P x.b ⊥)

def liftUnits := s ^ 2 + 1 +
  D.depth * (2 * (x.b ^ 2 + (s ^ 2 + (x.b + s) * (s + x.b))) + 1)

theorem lift_bound : x.liftUnits D ≤ x.N ^ 11 := by
  have h := le_trans (by decide : 2 ≤ 16) x.min_size
  have hs := x.faithful_size
  have hb := x.rows
  have ha := Size.one (show 1 ≤ x.N by omega)
  have h₁ := Nat.pow_le_pow_left hs 2
  have h₂ := Nat.pow_le_pow_left hb 2
  have h₃ := Size.mul (Size.add h (Size.one hb) (Size.one hs))
    (Size.add h (Size.one hs) (Size.one hb))
  have h₄ := Size.plus h h₂ (Size.plus h h₁ h₃)
  have h₅ := Size.plus h (Size.mul (Size.one h) h₄) ha
  exact Size.plus h (Size.plus h h₁ ha) (Size.mul ((x.image.depth D).trans h₂) h₅)

end Task

structure ImageProvider (d k : ℕ) where
  build (x : ImageTask d k) : Chain x.P x.b ⊥ × ℕ

namespace ImageProvider

variable (I : ImageProvider d k)

def Priced (r : Rates) :=
  ∀ x, (I.build x).2 ≤ r.localPrice.work.eval (Scales.mk d).P x.N

def AbelianBound := ∀ x, (I.build x).1.sizes.prod ≤ x.N ^ 4

def MultiplicityBound := ∀ x, (I.build x).1.narrow x.N

def lift (r : Rates) : Provider d k where
  build x :=
    let p := I.build x.image
    (x.restore p.1, p.2 + x.liftUnits p.1 * x.N ^ r.operation)

def lifting (r : Rates) : Monomial := ⟨0, 11 + r.operation⟩

theorem priced (h : I.Priced r) : (I.lift r).Priced (supplement r (lifting r)) := by
  intro H _ s x
  have he := Monomial.plus_eval r.localPrice.work (lifting r) (Scales.mk d).P_pos
    (le_trans (by decide : 2 ≤ 16) x.min_size)
  apply le_trans _ he
  apply Nat.add_le_add (h x.image)
  rw [lifting, Monomial.eval, Nat.pow_zero, Nat.one_mul, Nat.pow_add]
  exact Nat.mul_le_mul_right _ (x.lift_bound _)

theorem mass (r : Rates) (h : I.AbelianBound) : (I.lift r).AbelianBound := by
  intro H _ s x
  change (x.restore _).sizes.prod ≤ _
  exact le_trans (congrArg List.prod (x.restore_sizes (I.build x.image).1)).le (h x.image)

theorem narrow (r : Rates) (h : I.MultiplicityBound) : (I.lift r).MultiplicityBound :=
  fun x => x.restore_narrow _ (h x.image)

end ImageProvider

end GI.Tables.Fixed
