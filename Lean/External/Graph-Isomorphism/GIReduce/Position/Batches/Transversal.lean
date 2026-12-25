module

public import GITheory.Algebra.Finite.Local
public import GIReduce.Position.Batches.Derived

@[expose] public section

/-!
# Enumerating right cosets using subgroup membership

Inversion identifies the required right cosets with left cosets. The
orbit search keeps actual words in the input group as representatives,
so only a membership test for the subgroup is needed to compare them.
-/

namespace GI.Position.Batches

variable {S : Type*} [Group S] (L : Subgroup S)

def cosets : RightAction S (S ⧸ L) where
  act x g := g⁻¹ • x
  act_one x := by rw [inv_one, one_smul]
  act_mul x g h := by rw [mul_inv_rev, mul_smul]

theorem cosets_apply (g : S) :
    (cosets L).act (QuotientGroup.mk 1) g = QuotientGroup.mk g⁻¹ := by
  change (QuotientGroup.mk (g⁻¹ * 1) : S ⧸ L) = _
  rw [mul_one]

theorem cosets_iff (g r : S) :
    (cosets L).act (QuotientGroup.mk 1) g = (cosets L).act (QuotientGroup.mk 1) r ↔
      g*r⁻¹ ∈ L := by
  rw [cosets_apply, cosets_apply, QuotientGroup.eq, inv_inv]

variable (member : S → Bool) (hm : ∀ g, member g = true ↔ g ∈ L)

def cosetEq : DecidableEq (S ⧸ L) :=
  fun x y => Quotient.recOnSubsingleton₂ x y fun a b =>
    decidable_of_iff (member (a⁻¹ * b) = true) ((hm _).trans QuotientGroup.eq.symm)

variable (s : List S) (cap : ℕ)

def tails : List S :=
  let := cosetEq L member hm
  (Tables.Bounded.representatives (cosets L) (QuotientGroup.mk 1) s cap).getD []

def Covers (rs : List S) : Prop :=
  ∀ g, ∃ r ∈ rs, g*r⁻¹ ∈ L

theorem tails_spec [Finite S] (hs : listGroup s = ⊤) (hi : L.index ≤ cap) :
    (tails L member hm s cap).length ≤ cap ∧ Covers L (tails L member hm s cap) := by
  let := cosetEq L member hm
  have hb : GI.FiniteAlgebra.Transport.Small (cosets L) cap (listGroup s) (QuotientGroup.mk 1) := by
    intro u _
    let := Fintype.ofFinite (S ⧸ L)
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hi
    exact u.card_le_univ.trans hi
  obtain ⟨rs,hr⟩ := hb.representatives
  obtain ⟨hl,he⟩ := Tables.Bounded.representatives_valid hr
  simp only [tails]
  rw [hr, Option.getD_some]
  refine ⟨hl, fun g => ?_⟩
  obtain ⟨r,hrr,hg⟩ := he.complete g (hs.symm ▸ Subgroup.mem_top g)
  exact ⟨r,hrr,(cosets_iff L g r).mp hg.symm⟩

variable {P : Type*} [Fintype P] [DecidableEq P] [DecidableEq S] (ρ : RightAction S P)
  (ps : List P) (hρ : Function.Injective ρ.toPerm) (hp : ∀ p, p ∈ ps) (l : List S)

def transversals : List S :=
  tails (listGroup l) (Sift.fastMember ρ ps l) (Sift.fastMember_correct ρ hρ ps hp l) s cap

theorem transversals_spec (hs : listGroup s = ⊤) (hi : (listGroup l).index ≤ cap) :
    (transversals s cap ρ ps hρ hp l).length ≤ cap ∧
      Covers (listGroup l) (transversals s cap ρ ps hρ hp l) := by
  let : Finite S := Finite.of_injective ρ.toPerm hρ
  exact tails_spec _ _ _ _ _ hs hi

end GI.Position.Batches
