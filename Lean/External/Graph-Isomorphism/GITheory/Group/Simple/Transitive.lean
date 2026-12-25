module

public import GITheory.Group.Simple.Partners
public import GITheory.Group.Maps.Actions
public import GITheory.Group.Blocks

@[expose] public section

/-!
# Transitive powers of a nonabelian simple group

A faithful transitive action excludes every complete coordinate
subgroup from a point stabilizer. This forces the full projections to
occur in blocks of width at least two. The second estimate uses a
square in place of a half-integral exponent.
-/

namespace GI.RightAction.Transitive

variable {G X : Type*} [Group G] {ρ : RightAction G X}

theorem card (ht : ρ.Transitive) (x : X) :
    Nat.card G = Nat.card (ρ.stabilizer x) * Nat.card X := by
  choose r hr using ht x
  let f : ρ.stabilizer x × X → G := fun z => z.1.val * r z.2
  have hinj : Function.Injective f := by
    rintro ⟨a, y⟩ ⟨b, z⟩ h
    change a.val * r y = b.val * r z at h
    have ha := (ρ.mem_stabilizer x _).mp a.property
    have hb := (ρ.mem_stabilizer x _).mp b.property
    have hy := congrArg (ρ.act x) h
    rw [ρ.act_mul, ρ.act_mul, ha, hb, hr, hr] at hy
    subst z
    exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
  have hsurj : Function.Surjective f := by
    intro g
    let y := ρ.act x g
    have hs : g * (r y)⁻¹ ∈ ρ.stabilizer x := by
      rw [ρ.mem_stabilizer, ρ.act_mul]
      exact (ρ.act_eq_iff _ _ _).mp (hr y)
    exact ⟨(⟨_, hs⟩, y), inv_mul_cancel_right g (r y)⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm.trans (Nat.card_prod _ _)

theorem eq_one_of_conjugates (ht : ρ.Transitive) (hf : Function.Injective ρ.toPerm)
    (x : X) (g : G) (h : ∀ a, a * g * a⁻¹ ∈ ρ.stabilizer x) : g = 1 := by
  apply ρ.eq_of_act_eq hf
  intro y
  obtain ⟨a, rfl⟩ := ht x y
  have ha := (ρ.mem_stabilizer _ _).mp (h a)
  rw [ρ.act_mul, ρ.act_mul] at ha
  rw [ρ.act_one]
  simpa using congrArg (fun z => ρ.act z a) ha

end GI.RightAction.Transitive

namespace GI.Simple

variable {ι T X : Type*} [Group T]

def projection (D : Subgroup (ι → T)) (i : ι) : D →* T :=
  (Pi.evalMonoidHom (fun _ => T) i).comp D.subtype

@[simp] theorem projection_apply (D : Subgroup (ι → T)) (i : ι) (x : D) :
    projection D i x = x.val i := rfl

theorem projection_separates (D : Subgroup (ι → T)) (x : D)
    (h : ∀ i, projection D i x = 1) : x = 1 :=
  Subtype.ext (funext h)

variable (ρ : RightAction (ι → T) X) (ht : ρ.Transitive)
  (hf : Function.Injective ρ.toPerm) (x : X)
include ht hf

theorem missing_coordinate [Nontrivial T] (i : ι) :
    ∃ z, ¬ ∃ g : ρ.stabilizer x, projection _ i g = z ∧
      ∀ j, j ≠ i → projection _ j g = 1 := by
  classical
  by_contra! h
  obtain ⟨z, hz⟩ := exists_ne (1 : T)
  let a : ι → T := Function.update (1 : ι → T) i z
  have hfix (b : ι → T) : b * a * b⁻¹ ∈ ρ.stabilizer x := by
    obtain ⟨g, hgi, hg⟩ := h ((b * a * b⁻¹) i)
    have he : g.val = b * a * b⁻¹ := by
      funext j
      by_cases hj : j = i
      · subst j; exact hgi
      · rw [← projection_apply, hg j hj]
        simp [a, Function.update_of_ne hj]
    exact he ▸ g.property
  have ha := ht.eq_one_of_conjugates hf x a hfix
  exact hz (by simpa [a] using congrFun ha i)

variable [IsSimpleGroup T] [Group.IsPerfect T] [Finite T]

theorem stabilizer_partners [Fintype ι] :
    Partners (projection (ρ.stabilizer x)) Finset.univ :=
  partners_of_missing _ (missing_coordinate ρ ht hf x)

theorem transitive_product [Finite ι] (x : X) :
    2 ^ Nat.card ι ≤ Nat.card X ∧ minIndex T ^ Nat.card ι ≤ Nat.card X ^ 2 := by
  let _ := Fintype.ofFinite ι
  obtain ⟨h1, h2⟩ := order_bounds _ (stabilizer_partners ρ ht hf x)
    (projection_separates _)
  have hc := ht.card x
  rw [Nat.card_fun] at hc
  rw [hc] at h1 h2
  rw [mul_pow] at h2
  exact ⟨Nat.le_of_mul_le_mul_left h1 Nat.card_pos,
    Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos Nat.card_pos)⟩

end GI.Simple
