module

public import GITheory.Group.Height.Outer.Geck.Positive.Reversal
public import GITheory.Group.Height.Outer.Geck.Diagram.Orbit.Basic

@[expose] public section

/-!
# Coefficient fields of folded roots

Choose a simple root mapping to the specified representative of the
orbit. Its period under the diagram equals the size of the target orbit.
The resulting coefficient subfield is thus independent of the choice.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} {e : ℕ} [Fintype ι] [P.IsReduced]
    {K : Type*} [Field K]
    (h : TwistedType b e) (D : Diagram b) (τ : RingAut K) (O : Orb D)

def blockSimple : b.support :=
  (exists_folded_preimage h D O.rep).choose

theorem blockSimple_preimage :
    ∃ w : P.weylGroup, w ∈ folded D ∧ P.weylGroupToPerm w (blockSimple h D O).val = O.rep :=
  (exists_folded_preimage h D O.rep).choose_spec

theorem blockSimple_card : (orbit D (blockSimple h D O).val).card = O.val.card := by
  obtain ⟨w,hw,he⟩ := blockSimple_preimage h D O
  have hm : (orbit D (blockSimple h D O).val).map (P.weylGroupToPerm w).toEmbedding =
      O.val := by
    ext j
    obtain ⟨i,rfl⟩ := (P.weylGroupToPerm w).surjective j
    rw [← O.orbit_rep, ← he, folded_orbit_iff h D hw]
    exact Finset.mem_map' _
  rw [← hm, Finset.card_map]

def blockField : Subfield K :=
  orbitField D τ (blockSimple h D O)

theorem mem_blockField (x : K) : x ∈ blockField h D τ O ↔ (τ ^ O.val.card) x = x := by
  rw [blockField, mem_orbitField, blockSimple_card]

theorem blockField_mem {x : K} (hx : τ x = x) : x ∈ blockField h D τ O := by
  rw [mem_blockField]
  suffices ∀ n : ℕ, (τ ^ n) x = x from this _
  intro n
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ', RingAut.mul_apply, ih, hx]

end GI.Geck.Bruhat
end
