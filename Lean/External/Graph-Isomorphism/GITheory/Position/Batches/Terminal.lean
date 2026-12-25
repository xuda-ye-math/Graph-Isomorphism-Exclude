module

public import GITheory.Position.Support
public import GITheory.Group.Maps.Derived

@[expose] public section

/-!
# Largest perfect subgroups on specified positions

The derived series is computed inside the subgroup fixing the other
positions trivially. Only a logarithmic order bound for the ambient group
is needed. Mapping the result back proves the precise kernel criterion.
-/

namespace GI.Position.Batches

variable {S X : Type*} [Group S] (J : Subgroup S) (m : ℕ)

def terminal : Subgroup S :=
  (Subgroup.derivedSeries J m).map J.subtype

theorem terminal_le : terminal J m ≤ J := Subgroup.map_subtype_le _

theorem terminal_succ : terminal J (m+1) = ⁅terminal J m, terminal J m⁆ := by
  rw [terminal, Subgroup.derivedSeries_succ, Subgroup.map_commutator]
  rfl

theorem terminal_perfect [Finite J] (hm : Nat.card J ≤ 2^m) :
    Group.IsPerfect (terminal J m) := by
  rw [Subgroup.isPerfect_iff, ← terminal_succ, terminal, derivedSeries_stable hm _ (Nat.le_succ m)]
  rfl

theorem perfect_le_terminal {P : Subgroup S} [Group.IsPerfect P] (hp : P ≤ J) :
    P ≤ terminal J m := by
  induction m with
  | zero => simpa [terminal, Subgroup.derivedSeries_zero, Subgroup.map_top, Subgroup.subtype_range] using hp
  | succ m ih =>
    rw [terminal_succ]
    exact Subgroup.commutator_eq_self.symm.le.trans (Subgroup.commutator_mono ih ih)

variable (D : Slots S X) (I : Finset X)

def inside : Subgroup S where
  carrier := {s | ∀ x ∉ I, s ∈ D.idle x}
  one_mem' x _ := (D.idle x).one_mem
  mul_mem' hg hh x hx := (D.idle x).mul_mem (hg x hx) (hh x hx)
  inv_mem' hg x hx := (D.idle x).inv_mem (hg x hx)

variable [Fintype X]

theorem inside_iff (P : Subgroup S) : P ≤ inside D I ↔ D.support P ⊆ I := by
  constructor
  · intro hp x hx
    by_contra hn
    exact D.mem_support.mp hx fun _ hg => hp hg x hn
  · intro hs g hg x hx
    have hi : P ≤ D.idle x := Classical.byContradiction fun h => hx (hs (D.mem_support.mpr h))
    exact hi hg

theorem terminal_kernel [Finite S] {t : ℕ} (hm : Nat.card S ≤ 2^m) (hi : I.card ≤ t) :
    terminal (inside D I) m ≤ D.kernel t :=
  D.small_le (terminal_perfect _ m ((inside D I).card_le_card_group.trans hm))
    ((Finset.card_le_card ((inside_iff D I _).mp (terminal_le _ m))).trans hi)

theorem kernel_le_iff [Finite S] (hm : Nat.card S ≤ 2^m) (t : ℕ) (L : Subgroup S) :
    D.kernel t ≤ L ↔ ∀ I : Finset X, I.card ≤ t → terminal (inside D I) m ≤ L := by
  constructor
  · exact fun h I hi => (terminal_kernel m D I hm hi).trans h
  · intro h
    apply (Subgroup.closure_le L).mpr
    rintro g ⟨P,hp,hs,hg⟩
    exact h (D.support P) hs
      (perfect_le_terminal _ m ((inside_iff D _ _).mpr Finset.Subset.rfl) hg)

end GI.Position.Batches
