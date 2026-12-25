module

public import GIMachine.Quartic.Affine.Nonunit.Witness
public import GIReduce.Vector.Affine.Cuts.Basis

@[expose] public section

/-!
# Recovering the nonzero image vector in the given order

The image of a nonzero operator contains a nonzero spanning row.
Therefore the optional row chosen by the ordered scan has a value and
its payload is precisely the semantic image vector.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Formula GI.FiniteAlgebra Elimination

theorem imageVector_eq {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] (d : Coordinates (ZMod p) V) (T : Module.End (ZMod p) V)
    (hT : T ≠ 0) :
    GI.FiniteAlgebra.Nonunit.witness d (d.gens.map T) = some (d.imageVector T hT).val := by
  rw [Coordinates.imageVector]
  split
  next v hv =>
    have eval (h : v ∈ d.gens.map T ∧ v ≠ 0) :
        (And.casesOn (motive := fun _ => {w : V // w ≠ 0 ∧ w ∈ LinearMap.range T}) h
          (fun hx hn => ⟨v, hn, by
            obtain ⟨y,_,hy⟩ := List.mem_map.mp hx
            exact ⟨y,hy⟩⟩)).val = v := by
      cases h
      rfl
    exact hv.trans (congrArg some (eval (GI.FiniteAlgebra.Nonunit.witness_some d hv)).symm)
  next hv =>
    have he := GI.FiniteAlgebra.Nonunit.witness_none d hv
    rw [Coordinates.rowSpan_image,d.spans,Submodule.map_top] at he
    exact (hT (LinearMap.range_eq_bot.mp he)).elim

theorem imageVector {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    (d : ∀ a, Coordinates (ZMod (p a)) (V a)) (T : ∀ a, Module.End (ZMod (p a)) (V a))
    (hT : ∀ a, T a ≠ 0) (hc : Num Γ (fun a => (d a).tests.length))
    (ht : Word Γ (fun a => rows (d a).tests ((d a).gens.map (T a)))) :
    Word Γ (fun a => row (d a).tests ((d a).imageVector (T a) (hT a)).val) := by
  have hw := witness d (fun a => (d a).gens.map (T a)) hc ht
  apply (hw.drop (Num.const Γ 1)).congr
  intro a
  rw [imageVector_eq _ _ (hT a)]
  rfl

end GI.RAM.Quartic.Nonunit
