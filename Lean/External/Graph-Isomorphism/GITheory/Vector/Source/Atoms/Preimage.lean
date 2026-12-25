module

public import GITheory.Vector.Source.Atoms.Retained

@[expose] public section

/-!
# Simultaneous restriction on fixed large slots

All restrictions are imposed on the actual group. No independence of
the maps to the different formal groups is assumed. Evaluating a word
requires the coordinate maps and tests on their small observations.
-/

namespace GI.Vector.Source.Atoms

open Equiv

variable {H I : Type} [Group H] {Ω : I → Type} [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (Ω i)] (B : ∀ i, Fin 4 → Finset (Ω i))
    (J : ∀ i, Subgroup (Perm (Ω i))) (p : ∀ i, H →* formal (B i) (J i))

def signals : H →* ∀ i, Signal (B i) :=
  MonoidHom.pi fun i => (observe (B i) (J i)).comp (p i)

abbrev restrict := (signals B J p).ker

theorem mem_restrict (g : H) :
    g ∈ restrict B J p ↔ ∀ i, p i g ∈ retained (B i) (J i) :=
  ⟨fun h i => congrFun (MonoidHom.mem_ker.mp h) i,fun h => MonoidHom.mem_ker.mpr (funext h)⟩

def onRetained (i : I) : restrict B J p →* retained (B i) (J i) :=
  ((p i).comp (restrict B J p).subtype).codRestrict _
    (fun g => (mem_restrict B J p _).mp g.property i)

def onProduct (hJ : ∀ i, alternatingGroup (Ω i) ≤ J i) :
    restrict B J p →* ∀ i, Product (B i) :=
  MonoidHom.pi fun i => (retainedEquiv (B i) (J i) (hJ i)).toMonoidHom.comp
    (onRetained B J p i)

theorem onProduct_apply (hJ : ∀ i, alternatingGroup (Ω i) ≤ J i)
    (g : restrict B J p) (i : I) (c : Large (B i)) :
    (onProduct B J p hJ g i c).val = (p i g.val).val.1 c.val := rfl

variable [Fintype I]

def passes (g : H) : Bool := decide (∀ i, accepted (B i) (J i) (p i g) = true)

theorem passes_iff (g : H) : passes B J p g = true ↔ g ∈ restrict B J p := by
  rw [passes,decide_eq_true_iff,mem_restrict]
  exact forall_congr' fun i => accepted_iff _ _ _

theorem restrict_index : (restrict B J p).index ≤ 2 ^ (70 * Fintype.card I) := by
  rw [restrict,Subgroup.index_ker]
  refine (Subgroup.card_le_card_group _).trans ?_
  rw [Nat.card_pi]
  have hh := Finset.prod_le_prod (s := Finset.univ) (fun i _ => signal_order (B i))
  rw [Finset.prod_const,Finset.card_univ,← pow_mul] at hh
  exact hh

theorem restrict_index_le {m : ℕ} (hm : 2 ^ Fintype.card I ≤ m) :
    (restrict B J p).index ≤ m ^ 70 := by
  refine (restrict_index B J p).trans ?_
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left hm _

end GI.Vector.Source.Atoms
