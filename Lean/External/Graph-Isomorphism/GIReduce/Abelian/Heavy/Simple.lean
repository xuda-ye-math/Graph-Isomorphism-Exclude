module

public import GIReduce.Bound.Height.Detect.Recognize
public import GIReduce.Bound.Height.Step
public import GITheory.Group.Height.Proper.Count

@[expose] public section

/-!
# Exact integer mass from simple permutation projections

Recognized alternating groups use the capped price. For alternating
groups of degree below nine the cap cannot change the price. A single
simple projection of a nonabelian chief section determines a simple
factor and the two group orders determine its multiplicity.
-/

namespace GI.Abelian.Heavy.Compute

open GI.Height GI.Height.Compute GI.Service Subgroup Function

variable {G T X : Type} [Group G] [Group T] [IsSimpleGroup T] [Group.IsPerfect T]

omit [Group.IsPerfect T] in
theorem short_mass [Finite T] (h : letters T < 9) : mass T = Nat.log 2 (Nat.card T) := by
  by_cases hv : 5 ≤ letters T
  · obtain ⟨e⟩ := (letters_mem hv).2
    have : Nontrivial (Fin (letters T)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have hb : Height.Alternating.orderBits (letters T) ≤ 15 := by
      apply (Nat.log_mono_right (b := 2) (Nat.div_le_div_right
        (Nat.factorial_le (show letters T ≤ 8 by omega)))).trans
      decide
    rw [Height.Alternating.mass_eq hv e,Nat.card_congr e.toEquiv,
      nat_card_alternatingGroup,Nat.card_fin,Height.Alternating.massAt,
      min_eq_left (by unfold altCost; omega)]
    rfl
  rw [mass_other hv,volume.simple]

theorem simple_power [Finite G] [Finite T] {M : Subgroup G} [M.Normal]
    (hm : MinimalNormal M) (p : M →* T) (hp : Surjective p) :
    Nat.log (Nat.card T) (Nat.card M) * mass T = mass M := by
  obtain ⟨I,_,_,⟨e⟩⟩ := Simple.power_of_separating (MinimalNormal.conjugate p)
    (MinimalNormal.conjugate_surjective p hp) (hm.separates p hp)
  rw [mass.congr e,mass.power,Nat.card_congr e.toEquiv,Nat.card_fun,
    Nat.log_pow (Finite.one_lt_card (α := T))]

variable [Fintype X] [DecidableEq X] [DecidableEq T]
    (D : Domain T X) (s : List T) (hs : listGroup s = ⊤)

def simple : ℕ :=
  match Detect.recognize D s hs with
  | none => Nat.log 2 (D.order s)
  | some v => Height.Alternating.massAt v

theorem simple_eq [Finite T] : simple D s hs = mass T := by
  unfold simple
  split
  · rename_i he
    rw [short_mass ((Detect.recognize_none D s hs).mp he),D.order_eq,hs,card_top]
  · rename_i v he
    obtain ⟨hv,⟨e⟩⟩ := (Detect.recognize_iff D s hs).mp he
    exact (Height.Alternating.mass_eq (by omega) e).symm

variable {n : ℕ} (y : Projection G n) (t : List G) (ht : listGroup t = ⊤)

def factorMass (size : ℕ) :=
  let l := t.map y.p
  Nat.log (y.domain.order l) size *
    simple y.domain l (by rw [listGroup_map,ht,Subgroup.map_top_of_surjective _ y.onto])

theorem factorMass_eq (size : ℕ) : factorMass y t ht size =
    Nat.log (Nat.card y.T) size * mass y.T := by
  simp only [factorMass]
  rw [simple_eq,Domain.order_eq,listGroup_map,ht,
    Subgroup.map_top_of_surjective _ y.onto,card_top]

end GI.Abelian.Heavy.Compute
