module

public import GITheory.Bound.Enlarge.Patch
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Independent patch subgroups

Every patch in the enlarged kernel is the restriction of an old
kernel element. Patches on distinct parts fix one another's rows.
Finitely many of them generate the enlarged kernel, including for
empty domains.
-/

namespace GI.Faithful.Linked.Projection

variable {G Q I X : Type*} [Group G] [Group Q] [DecidableEq I] (P : Projection G Q I X)

def prior : P.top.ker →* P.read.ker :=
  (P.lift.comp P.top.ker.subtype).codRestrict P.read.ker (fun x => x.property)

def localImage (i : I) := (P.patch i).comp P.prior

omit [DecidableEq I] in
theorem kernel_ext {g h : P.read.ker} (he : ∀ x, P.value g.val x = P.value h.val x) :
    g = h := Subtype.ext (P.ext
      ((show P.read g.val = 1 from g.property).trans (show P.read h.val = 1 from h.property).symm) he)

theorem patch_eq (i : I) (g h : P.read.ker) :
    P.patch i g = P.patch i h ↔
      ∀ x, P.owner x = i → P.value g.val x = P.value h.val x := by
  constructor
  · intro he x hx
    rw [← P.patch_inside i g hx,he,P.patch_inside i h hx]
  intro he
  apply P.kernel_ext
  intro x
  by_cases hx : P.owner x = i
  · rw [P.patch_inside i g hx,P.patch_inside i h hx,he _ hx]
  rw [P.patch_outside i g hx,P.patch_outside i h hx]

theorem patch_idempotent (i : I) (g : P.read.ker) : P.patch i (P.patch i g) = P.patch i g :=
  (P.patch_eq _ _ _).mpr (fun _ hx => P.patch_inside _ _ hx)

theorem patch_one (i : I) (g : P.read.ker) :
    P.patch i g = 1 ↔ ∀ x, P.owner x = i → P.value g.val x = x := by
  rw [← (P.patch i).map_one,P.patch_eq]
  simp only [Subgroup.coe_one,map_one,Equiv.Perm.one_apply]

theorem patch_other (i j : I) (h : i ≠ j) (g : P.read.ker) : P.patch j (P.patch i g) = 1 :=
  (P.patch_one _ _).mpr fun _ hx => P.patch_outside _ _ (hx ▸ h.symm)

theorem patch_range (i : I) : (P.localImage i).range = (P.patch i).range := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    exact ⟨P.prior g,rfl⟩
  rintro _ ⟨g,rfl⟩
  obtain ⟨y,ht,he⟩ := P.replay g.val i
  exact ⟨⟨y,ht.trans g.property⟩,(P.patch_eq _ _ _).mpr he⟩

theorem partial_patches (D : Subgroup P.read.ker) (g : P.read.ker)
    (h : ∀ i, P.patch i g ∈ D) (s : Finset I) :
    ∃ y ∈ D, (∀ i ∈ s, P.patch i y = P.patch i g) ∧ ∀ i ∉ s, P.patch i y = 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,D.one_mem,fun i hi => (Finset.notMem_empty _ hi).elim,
      fun i _ => map_one _⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy,h₁,h₂⟩ := ih
    refine ⟨P.patch i g*y,D.mul_mem (h i) hy,?_,?_⟩
    · intro j hj
      rw [map_mul]
      by_cases hji : j = i
      · subst j
        rw [P.patch_idempotent,h₂ i hi,mul_one]
      rw [P.patch_other _ _ (Ne.symm hji),h₁ j ((Finset.mem_insert.mp hj).resolve_left hji),one_mul]
    intro j hj
    rw [Finset.mem_insert,not_or] at hj
    rw [map_mul,P.patch_other _ _ (Ne.symm hj.1),h₂ j hj.2,one_mul]

theorem assemble [Finite I] (D : Subgroup P.read.ker) (g : P.read.ker)
    (h : ∀ i, P.patch i g ∈ D) : g ∈ D := by
  let := Fintype.ofFinite I
  obtain ⟨y,hy,he,_⟩ := P.partial_patches D g h Finset.univ
  have hm : y = g := P.kernel_ext fun x =>
    (P.patch_eq _ _ _).mp (he (P.owner x) (Finset.mem_univ _)) x rfl
  exact hm ▸ hy

end GI.Faithful.Linked.Projection
