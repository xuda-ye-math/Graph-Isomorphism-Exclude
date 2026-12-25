module

public import GITheory.Group.Height.Outer.Geck.Diagram.Orbit.Parameter
public import GITheory.Group.Height.Outer.Geck.Diagram.Unique.Block

@[expose] public section

/-!
# An exact parametrization of the two simple fixed root groups

A product of elements in the individual root groups is a word with
one arbitrary parameter at each position. Fixedness forces all these
parameters to come from the first one under the field automorphism.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
    {b : P.Base} {K : Type*} [Field K] [Fintype ι] [P.IsReduced] {e : ℕ}
    (h : TwistedType b e) (D : Diagram b) (σ : RingAut K) (i : b.support) (s : Bool)

include h

theorem mem_orbitBlock_signed (g : Rep b K) :
    g ∈ orbitBlock D K (orb D (source i s)) ↔
      ∃ f, g = orbitSequence D i s f (orbit D i.val).card := by
  refine ⟨fun hg => ?_,fun ⟨f,he⟩ => he ▸ orbitSequence_mem D i s f _⟩
  obtain ⟨u,hu,he⟩ := block_product_root h D K _ _ (orbitList_nodup D (source i s))
    (mem_orbitList D (source i s)) g hg
  have hx (n : ℕ) : ∃ a, simpleElement ((D.base ^ n) i) s a = u ((D.root ^ n) (source i s)) := by
    rw [← orbit_source]
    obtain ⟨a,ha⟩ := Frame.root_le_root (frame b K _) (Frame.simple K ((D.base ^ n) i) s)
      (hu (source ((D.base ^ n) i) s))
    exact ⟨a,(Frame.simple_element _ _ _).symm.trans ha⟩
  choose f hf using hx
  refine ⟨f,?_⟩
  rw [he,orbitList,List.map_map,orbit_card_source]
  exact orbitProduct.congr _ _ (fun n _ => (hf n).symm)

variable [Finite K]

theorem mem_fixedBlock_signed (g : Rep b K) :
    g ∈ fixedBlock D σ (orb D (source i s)) ↔ ∃ a, simpleOrbit D σ i s a = g := by
  refine ⟨fun hg => ?_,fun ⟨a,he⟩ => he ▸ simpleOrbit_block h D σ i s a⟩
  obtain ⟨_,he⟩ := (mem_orbitBlock_signed h D i s g).mp hg.1
  exact ⟨_,orbitSequence_fixed h D σ i s hg.2 he⟩

theorem mem_fixedBlock_simple (g : Rep b K) :
    g ∈ fixedBlock D σ (orb D i.val) ↔ ∃ a, simpleOrbit D σ i false a = g :=
  mem_fixedBlock_signed h D σ i false g

theorem mem_fixedBlock_negative (g : Rep b K) :
    g ∈ fixedBlock D σ (orb D (P.reflectionPerm i i)) ↔ ∃ a, simpleOrbit D σ i true a = g :=
  mem_fixedBlock_signed h D σ i true g

end GI.Geck.Bruhat

end
