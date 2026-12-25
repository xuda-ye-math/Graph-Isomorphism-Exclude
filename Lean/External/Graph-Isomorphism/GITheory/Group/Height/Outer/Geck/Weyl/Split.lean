module

public import GITheory.Group.Height.Outer.Geck.Weyl.Frame
public import GITheory.Group.Height.Outer.Geck.Line.Independent
public import GITheory.Group.Height.Outer.Geck.Mixed.Characters

@[expose] public section

/-!
# The split family of root characters

Independence of root frames places each diagonal conjugate on the
same root line. Reading the pivot then determines the parameter. This
produces all squares on every root, and separates the characters on
either side of the base for fields of size greater than five.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] {j : ι}

theorem Frame.conj_element (s : Coloring b) (C : Frame b K j) (d : diagonal b K) (x : K) :
    d.val * C.element x * d.val⁻¹ = C.element ((rootCharacter b K j d).val * x) := by
  let a : monomial b K := ⟨d.val,d.property.1⟩
  have he := C.conj_root a
  rw [(mem_diagonal_iff a).mp d.property,map_one,Equiv.Perm.one_apply,← C.root_eq (frame b K j)] at he
  have hm : d.val * C.element x * d.val⁻¹ ∈ C.root := by
    rw [← he]
    exact ⟨C.element x,⟨x,rfl⟩,rfl⟩
  obtain ⟨y,hy⟩ := (C.mem_root _).mp hm
  have h := congrArg C.read hy
  rw [C.read_element,C.read_diagonal s,C.read_element] at h
  rw [← hy,h]

def splitWeights (s : Coloring b) (K : Type*) [Field K] :
    RootWeights (diagonal b K) (fun i => (frame b K i).root) (fun _ => K) where
  x i := (frame b K i).element
  add i := (frame b K i).element_add
  inj i := (frame b K i).element_injective
  mem i := (frame b K i).mem_root
  χ := rootCharacter b K
  scale i := Frame.conj_element s (frame b K i)

theorem split_weights_torus (s : Coloring b) (i : b.support) (c : Kˣ) :
    ∃ d : diagonal b K, ∀ j, (splitWeights s K).χ j d = c ^ P.pairing j i :=
  ⟨⟨_,torus_mem_diagonal i c⟩,fun j => rootCharacter_torus i c j⟩

theorem split_squares (s : Coloring b) (K : Type*) [Field K] :
    (splitWeights s K).Squares :=
  (splitWeights s K).simple_squares b id (split_weights_torus s)

theorem split_sides (s : Coloring b) (K : Type*) [Field K] [Finite K] (hq : 5 < Nat.card K) :
    (splitWeights s K).Squares ∧
    ((splitWeights s K).reindex (fun i : {i // b.IsPos i} => i.val)).Separated ∧
    ((splitWeights s K).reindex (fun i : {i // ¬b.IsPos i} => i.val)).Separated :=
  (splitWeights s K).simple_sides b (split_weights_torus s) hq

end GI.Geck.Bruhat
end
