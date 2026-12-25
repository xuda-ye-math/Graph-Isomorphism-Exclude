module

public import GITheory.Group.Height.Outer.Geck.Diagram.Orbit.Source

@[expose] public section

/-!
# Parameters of fixed matrices on a simple orbit

The matrix entry in each Cartan row of the orbit is the corresponding
field image of the first entry. Returning to the initial row proves
that entry lies in the orbit field. Hence a fixed ordered word in the
simple factors equals the orbit word determined by this one entry.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
    {b : P.Base} {K : Type*} [Field K] [Finite K] [Fintype ι] [P.IsReduced] {e : ℕ}
    (h : TwistedType b e) (D : Diagram b) (σ : RingAut K) (i : b.support) (s : Bool)

theorem simpleParam_twist (g : group b K) :
    simpleParam (D.base i) s (D.twist σ g).val = σ (simpleParam i s g.val) := by
  rw [simpleParam,simpleParam,twist_source,matrix_apply,matrix_apply,← action_single D σ]
  change (D.twistHom σ g).val (D.action σ (Pi.single (.inr (source i (!s))) 1))
    (.inl (D.base i)) = _
  rw [← D.twist_spec,D.action_left]

theorem simpleParam_pow {g : Rep b K} (hg : g ∈ fixedGroup D σ) (n : ℕ) :
    simpleParam ((D.base ^ n) i) s g = (σ ^ n) (simpleParam i s g) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    obtain ⟨hm,hf⟩ := (mem_fixedGroup D σ _).mp hg
    have he := simpleParam_twist D σ ((D.base ^ n) i) s ⟨g,hm⟩
    rw [hf] at he
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,RingAut.mul_apply,← ih]
    exact he

theorem simpleParam_mem {g : Rep b K} (hg : g ∈ fixedGroup D σ) :
    simpleParam i s g ∈ orbitField D σ i := by
  rw [mem_orbitField,← simpleParam_pow D σ i s hg,orbit_base_card]

include h in
theorem orbitSequence_fixed {f : ℕ → K} {g : Rep b K}
    (hg : g ∈ fixedGroup D σ) (he : g = orbitSequence D i s f (orbit D i.val).card) :
    simpleOrbit D σ i s ⟨_,simpleParam_mem D σ i s hg⟩ = g := by
  refine Eq.trans (b := orbitSequence D i s f (orbit D i.val).card) ?_ he.symm
  unfold simpleOrbit orbitSequence
  refine orbitProduct.congr _ _ (fun n hn => ?_)
  change simpleElement _ s ((σ ^ n) (simpleParam i s g)) = _
  rw [← simpleParam_pow D σ i s hg,he,orbitSequence_entry h D i s f le_rfl hn]

end GI.Geck.Bruhat

end
