module

public import GITheory.Group.Height.Formula

@[expose] public section

/-!
# The two characteristic nonabelian parts of a layer

The second part consists of alternating factors of type II. Every
other nonabelian factor belongs to the first. Defining the parts by
all simple quotients makes their invariance independent of a choice
of direct product coordinates.
-/

namespace GI.Height

open Function Subgroup

open scoped Classical in
noncomputable def late (T : Type) [Group T] : Bool :=
  decide (5 ≤ letters T ∧ ¬ TypeI T)

theorem late_iff {T : Type} [Group T] : late T ↔ 5 ≤ letters T ∧ ¬ TypeI T := by
  classical
  rw [late,decide_eq_true_eq]

theorem late_congr {T U : Type} [Group T] [Group U] (e : T ≃* U) : late T = late U := by
  apply Bool.eq_iff_iff.mpr
  rw [late_iff,late_iff,letters_congr e,typeI_congr e]

def band (G : Type) [Group G] (b : Bool) : Subgroup G where
  carrier := {x | x ∈ commutator G ∧
    ∀ (T : Type) [Group T] [IsSimpleGroup T] [Group.IsPerfect T] (p : G →* T),
      Surjective p → late T ≠ b → p x = 1}
  one_mem' := ⟨one_mem _,fun _ _ _ _ p _ _ => p.map_one⟩
  mul_mem' {x y} hx hy := ⟨Subgroup.mul_mem _ hx.1 hy.1,fun T _ _ _ p hp h => by
    rw [map_mul,hx.2 T p hp h,hy.2 T p hp h,mul_one]⟩
  inv_mem' {x} hx := ⟨Subgroup.inv_mem _ hx.1,fun T _ _ _ p hp h => by rw [map_inv,hx.2 T p hp h,inv_one]⟩

variable {G H : Type} [Group G] [Group H] {b : Bool}

theorem band_le (G : Type) [Group G] (b : Bool) : band G b ≤ commutator G :=
  fun _ hx => hx.1

theorem band_map (q : G →* H) (hq : Surjective q) (b : Bool) :
    (band G b).map q ≤ band H b := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨Subgroup.map_derivedSeries_le_derivedSeries q 1 ⟨x,hx.1,rfl⟩,fun T _ _ _ p hp h =>
    hx.2 T (p.comp q) (hp.comp hq) h⟩

theorem band_equiv (e : G ≃* H) (b : Bool) : (band G b).map e.toMonoidHom = band H b := by
  refine le_antisymm (band_map _ e.surjective _) ?_
  intro y hy
  exact ⟨e.symm y,band_map e.symm.toMonoidHom e.symm.surjective b
    (mem_map_of_mem _ hy),e.apply_symm_apply _⟩

instance band_characteristic (G : Type) [Group G] (b : Bool) : (band G b).Characteristic :=
  characteristic_iff_map_eq.mpr fun e => band_equiv e b

namespace Layer

theorem center_iff (h : Layer G) (x : G) : x ∈ center G ↔
    ∀ (T : Type) [Group T] [IsSimpleGroup T] [Group.IsPerfect T] (p : G →* T),
      Surjective p → p x = 1 := by
  constructor
  · intro hx T _ _ _ p hp
    rw [← Subgroup.mem_bot,← Simple.center_bot,mem_center_iff]
    intro t
    obtain ⟨g,rfl⟩ := hp t
    rw [← map_mul,← map_mul,mem_center_iff.mp hx g]
  intro hx
  apply mem_center_iff.mpr
  intro g
  apply commutatorElement_eq_one_iff_mul_comm.mp
  apply h _ (commutator_mem_commutator (mem_top g) (mem_top x))
  intro T _ _ _ p hp
  rw [map_commutatorElement,hx T p hp,commutatorElement_one_right]

theorem derived_center (h : Layer G) : commutator G ⊓ center G = ⊥ := by
  apply bot_unique
  exact fun x hx => mem_bot.mpr (h x hx.1 ((h.center_iff x).mp hx.2))

theorem disjoint (h : Layer G) : band G false ⊓ band G true = ⊥ := by
  apply bot_unique
  intro x hx
  apply mem_bot.mpr
  apply h x hx.1.1
  intro T _ _ _ p hp
  by_cases hT : late T = false
  · exact hx.2.2 T p hp (by simp [hT])
  exact hx.1.2 T p hp hT

theorem commute (h : Layer G) : ⁅band G false,band G true⁆ = ⊥ :=
  bot_unique ((commutator_le_inf _ _).trans h.disjoint.le)

end Layer
end GI.Height

