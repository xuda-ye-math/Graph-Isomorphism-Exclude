module

public import GITheory.Group.Height.Outer.Geck.Diagram.Orbit.Entry
public import GITheory.Group.Height.Outer.Geck.Diagram.Blocks
public import GITheory.Group.Height.Outer.Geck.Line.Independent

@[expose] public section

/-!
# Signed simple roots and their fixed blocks

Changing the sign preserves the length of an orbit. The simple
elements at its successive positions lie in the corresponding
absolute root groups and their products lie in the orbit block.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
    {b : P.Base} {K : Type*} [Field K] [Fintype ι] [P.IsReduced] {e : ℕ}
    (h : TwistedType b e) (D : Diagram b) (σ : RingAut K) (i : b.support) (s : Bool)

omit [Fintype ι] [P.IsReduced] in
theorem orbit_source (n : ℕ) :
    source ((D.base ^ n) i) s = (D.root ^ n) (source i s) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,twist_source,ih]

omit [Fintype ι] [P.IsReduced] in
theorem source_injective (s : Bool) : Function.Injective (fun j : b.support => source j s) := by
  intro j k he
  cases s
  · exact Subtype.ext he
  have hh := congrArg (fun r => P.reflectionPerm r r) he
  change P.reflectionPerm (P.reflectionPerm j j) (P.reflectionPerm j j) =
    P.reflectionPerm (P.reflectionPerm k k) (P.reflectionPerm k k) at hh
  exact Subtype.ext ((P.indexNeg.neg_neg j).symm.trans (hh.trans (P.indexNeg.neg_neg k)))

omit [P.IsReduced] in
theorem orbit_card_source : (orbit D (source i s)).card = (orbit D i.val).card := by
  apply Nat.dvd_antisymm
  · rw [← orbit_pow_eq_iff,← orbit_source,orbit_base_card]
  rw [← orbit_pow_eq_iff,← orbit_base_val]
  have he := orbit_pow_card D (source i s)
  rw [← orbit_source] at he
  exact congrArg Subtype.val (source_injective (b := b) s he)

theorem orbitSequence_mem (f : ℕ → K) (d : ℕ) :
    orbitSequence D i s f d ∈ orbitBlock D K (orb D (source i s)) := by
  refine orbitProduct.mem d _ _ (fun n => ?_)
  have hn : source ((D.base ^ n) i) s ∈ (orb D (source i s)).val := by
    rw [orbit_source]
    exact orbit_pow_mem _ _ _
  apply root_le_orbitBlock D K _ hn
  rw [← (Frame.simple K ((D.base ^ n) i) s).root_eq (frame b K _)]
  exact ⟨f n,Frame.simple_element _ _ _⟩

include h in
theorem simpleOrbit_block [Finite K] (a : orbitField D σ i) :
    simpleOrbit D σ i s a ∈ fixedBlock D σ (orb D (source i s)) :=
  ⟨orbitSequence_mem D i s (fun n => (σ ^ n) a.val) _,simpleOrbit_fixed h D σ i s a⟩

end GI.Geck.Bruhat

end
