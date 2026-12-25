module

public import GITheory.Group.Height.Outer.Geck.Diagram.Ordered.Collection
public import GITheory.Group.Height.Outer.Geck.Diagram.Unique.Block

@[expose] public section

/-!
# Uniqueness of the orbit factors

Each factor can itself be expressed in any order on its orbit. Root
parameters on different orbits assemble into one function on roots,
so uniqueness for the absolute root product applies to the blocks.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    [Fintype ι] [P.IsReduced] {i j : ι} {g h x : Rep b K}

namespace Ordered

variable {e : ℕ} (ht : TwistedType b e) (D : Diagram b)

theorem part_congr (O : Orb D) {f f' : ι → K} (he : ∀ i ∈ O.val, f i = f' i) :
    part D f O = part D f' O := by
  unfold part product
  congr 1
  exact List.map_congr_left (fun i hi => congrArg (frame b K i).element
    (he i (Finset.mem_toList.mp hi)))

include ht

theorem lift_parts {f : Orb D → Rep b K} (hf : ∀ O, f O ∈ orbitBlock D K O) :
    ∃ a : ι → K, f = part D a := by
  have h : ∀ O, ∃ a : ι → K, f O = part D a O := fun O =>
    block_product ht D K O O.val.toList O.val.nodup_toList
      (fun _ => Finset.mem_toList) _ (hf O)
  choose a ha using h
  refine ⟨fun i => a (orb D i) i,?_⟩
  funext O
  refine (ha O).trans (part_congr D O ?_)
  intro i hi
  rw [(O.eq_iff i).mpr hi]

theorem unique_parts {f f' : Orb D → Rep b K}
    (hf : ∀ O, f O ∈ orbitBlock D K O) (hf' : ∀ O, f' O ∈ orbitBlock D K O)
    (he : ((blocks D).map f).prod = ((blocks D).map f').prod) :
    ∀ O, b.IsPos O.rep → f O = f' O := by
  obtain ⟨a,rfl⟩ := lift_parts ht D hf
  obtain ⟨a',rfl⟩ := lift_parts ht D hf'
  rw [parts,parts] at he
  have h := unique (roots D) (nodup_roots D) (fun i => (mem_roots D i).mp) he
  intro O hp
  apply part_congr
  intro i hi
  exact h i (List.mem_flatMap.mpr ⟨O,(mem_blocks D O).mpr hp,Finset.mem_toList.mpr hi⟩)

end Ordered
end GI.Geck.Bruhat
end
