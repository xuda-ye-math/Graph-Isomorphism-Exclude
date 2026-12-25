module

public import GITheory.Group.Height.Outer.PSU.Matrix.Kernel
public import GITheory.Group.Height.Outer.PSU.Field.Isometry

@[expose] public section

/-!
# The last coefficient detects the orientation

Extend the last coordinate by zero outside the translation group.
The two possible coefficient actions commute. Consequently the next
derived subgroup fixes this function everywhere.
-/

noncomputable section

namespace GI.Height.OuterBudget.Unitary

open scoped commutatorElement

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]

open Classical in
def coefficient (q : SU ι F →* T) (t : T) : F :=
  if h : t ∈ translations q then
    Classical.choose (Classical.choose_spec h) else 0

theorem coefficient_outside {q : SU ι F →* T} {t : T} (h : t ∉ translations q) :
    coefficient q t = 0 := by
  rw [coefficient,dite_eq_right h]

theorem coefficient_shift {u : F} (hu : star u ≠ u) (q : SU ι F →* T)
    (hk : q.ker ≤ Subgroup.center (SU ι F)) (x : ι → F) (z : F) (h : Admissible x z) :
    coefficient q (q (shift x z h)) = z := by
  have ht : q (shift x z h) ∈ translations q := ⟨x,z,h,rfl⟩
  rw [coefficient,dite_eq_left ht]
  exact (shift_eq_projective hu q hk (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec ht)))).2

def Oriented (q : SU ι F →* T) (a : MulAut T) : Prop :=
  (∀ t, coefficient q (a t) = coefficient q t) ∨
    (∀ t, coefficient q (a t) = -star (coefficient q t))

def fixesCoefficient (q : SU ι F →* T) : Subgroup (MulAut T) where
  carrier := {a | ∀ t, coefficient q (a t) = coefficient q t}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb t => (ha (b t)).trans (hb t)
  inv_mem' := by
    intro a ha t
    exact (ha (a.symm t)).symm.trans (congrArg (coefficient q) (a.apply_symm_apply t))

theorem Oriented.commutator {q : SU ι F →* T} {a b : MulAut T}
    (ha : Oriented q a) (hb : Oriented q b) : ⁅a,b⁆ ∈ fixesCoefficient q := by
  have h (x : T) : coefficient q (a (b x)) = coefficient q (b (a x)) := by
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb,hb,ha]
  intro t
  rw [commutatorElement_def,mul_assoc,← mul_inv_rev,MulAut.mul_apply,MulAut.mul_apply,h,
    ← MulAut.mul_apply,← MulAut.mul_apply,mul_inv_cancel]
  rfl

theorem oriented_of_law [Finite F] {δ u : F} (hu : star u ≠ u) (hd : δ ≠ 0)
    (hs : star δ = -δ) (q : SU ι F →* T) (hk : q.ker ≤ Subgroup.center (SU ι F))
    (a : MulAut T) (ht : (translations q).map a.toMonoidHom = translations q)
    {A : (ι → F) →+ (ι → F)} {D : (ι → F) → F} (h : ChartLaw δ A D)
    (hem : ∀ x z h, ∃ k, a (q (shift x z h)) = q (shift (A x) (z+D x) k)) :
    Oriented q a := by
  have ho (t : T) (hn : t ∉ translations q) : coefficient q (a t) = 0 := by
    apply coefficient_outside
    intro hm
    rw [← ht] at hm
    obtain ⟨s,hs',he⟩ := hm
    exact hn (a.injective he ▸ hs')
  rcases h.orientation hd hs hu with hl|hr
  · left
    intro t
    by_cases ht : t ∈ translations q
    · obtain ⟨x,z,hx,rfl⟩ := ht
      obtain ⟨k,hk'⟩ := hem x z hx
      rw [hk',coefficient_shift hu q hk,coefficient_shift hu q hk,hl,add_zero]
    exact (ho _ ht).trans (coefficient_outside ht).symm
  right
  intro t
  by_cases ht : t ∈ translations q
  · obtain ⟨x,z,hx,rfl⟩ := ht
    obtain ⟨k,hk'⟩ := hem x z hx
    rw [hk',coefficient_shift hu q hk,coefficient_shift hu q hk,hr,hx.diagonal]
    abel
  rw [ho _ ht,coefficient_outside ht,star_zero,neg_zero]

end GI.Height.OuterBudget.Unitary
