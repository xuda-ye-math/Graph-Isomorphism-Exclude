module

public import GITheory.Auxiliary.SingleExponential.Components.Labels

@[expose] public section

/-!
# Compatible comparisons over moving indices

A pass at each index may use its own pair of endpoint units. Only the
permutation is shared. Fullness needs one target check and a source
check on each generator at each index. The proof applies also to
operator and path comparisons with their own transport laws.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue

structure Transport (G Z : Type*) [Group G] where
  labels : Z → Z → Set G
  identity : ∀ z, 1 ∈ labels z z
  mul : ∀ {x y z g h}, g ∈ labels x y → h ∈ labels y z → g*h ∈ labels x z
  inv : ∀ {x y g}, g ∈ labels x y → g⁻¹ ∈ labels y x

variable {G I Z : Type*} [Group G]

namespace Transport

variable (A : Transport G Z) (ρ : RightAction G I) (x y : I → Z)

def table : Table G I := fun i j => {g | ρ.act i g = j ∧ g ∈ A.labels (x i) (y j)}

theorem compatible : Compatible ρ (A.table ρ x y) where
  moves := by intro _ _ _ h; exact h.1
  ternary := by
    intro i j l t g h k a b c
    refine ⟨?_,A.mul (A.mul a.2 (A.inv b.2)) c.2⟩
    rw [ρ.act_mul,ρ.act_mul,a.1,← b.1,ρ.act_inv,c.1]

theorem entry (i j : I) : TernaryClosed (A.table ρ x y i j) :=
  fun _ _ _ a b c => (A.compatible ρ x y).ternary a b c

abbrev simultaneous := Matches ρ (A.table ρ x y)

theorem simultaneous_iff (g : G) :
    g ∈ A.simultaneous ρ x y ↔ ∀ i, g ∈ A.labels (x i) (y (ρ.act i g)) :=
  ⟨fun h i => (h i).2,fun h i => ⟨rfl,h i⟩⟩

def subgroup : Subgroup G where
  carrier := A.simultaneous ρ x x
  one_mem' := (A.simultaneous_iff ρ x x _).mpr fun i => by rw [ρ.act_one]; exact A.identity _
  mul_mem' := by
    intro g h hg hh
    apply (A.simultaneous_iff ρ x x _).mpr
    intro i
    rw [ρ.act_mul]
    exact A.mul (hg i).2 (hh (ρ.act i g)).2
  inv_mem' := by
    intro g hg
    apply (A.simultaneous_iff ρ x x _).mpr
    intro i
    have h := (hg (ρ.act i g⁻¹)).2
    rw [ρ.inv_act] at h
    exact A.inv h

theorem full_iff (l : List G) (hl : listGroup l = ⊤) :
    A.simultaneous ρ x y = Set.univ ↔
      (∀ i, 1 ∈ A.labels (x i) (y i)) ∧
      ∀ g ∈ l, ∀ i, g ∈ A.labels (x i) (x (ρ.act i g)) := by
  constructor
  · intro h
    have all (g : G) := (A.simultaneous_iff ρ x y g).mp (h.symm ▸ Set.mem_univ g)
    have unit (i : I) : 1 ∈ A.labels (x i) (y i) := by simpa only [ρ.act_one] using all 1 i
    exact ⟨unit,fun g _ i => by
      simpa only [inv_one,mul_one] using A.mul (all g i) (A.inv (unit (ρ.act i g)))⟩
  · rintro ⟨unit,steps⟩
    have le : listGroup l ≤ A.subgroup ρ x :=
      (Subgroup.closure_le _).mpr fun g hg => (A.simultaneous_iff ρ x x _).mpr (steps g hg)
    rw [hl] at le
    refine Set.eq_univ_of_forall fun g => (A.simultaneous_iff ρ x y g).mpr fun i => ?_
    have h : g ∈ A.simultaneous ρ x x := le (Subgroup.mem_top g)
    simpa only [mul_one] using A.mul (h i).2 (unit (ρ.act i g))

theorem full_entry (h : A.simultaneous ρ x y = Set.univ)
    {i j : I} {g : G} (hg : ρ.act i g = j) : g ∈ A.table ρ x y i j := by
  subst j
  exact (show g ∈ A.simultaneous ρ x y from h.symm ▸ Set.mem_univ g) i

end Transport

variable {F W : Type*} [Field F] [Ring W] [Algebra F W] [Finite W]

def physical (P R : Family F G W) : Transport G W where
  labels := solutions P R
  identity x := ⟨1,1,Pass.one P R x⟩
  mul := compose
  inv := reverse

theorem individual {P R : Family F G W} {x y : W} {g : G} (h : g ∈ solutions P R x y)
    (ρ : RightAction G I) (a : I → Address P R)
    (ha : ∀ i g, (motion P R).act (a i) g = a (ρ.act i g)) :
    g ∈ (physical P R).simultaneous ρ (fun i => cut P R (a i) x)
      (fun i => cut P R (a i) y) := by
  obtain ⟨p,r,hp⟩ := h
  refine fun i => ⟨rfl,p,r,?_⟩
  change Pass P R (cut P R (a i) x) (cut P R (a (ρ.act i g)) y) g p r
  rw [← ha]
  exact cut_pass hp _

end GI.Auxiliary.SingleExponential.Components
