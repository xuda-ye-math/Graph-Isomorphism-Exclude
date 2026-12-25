module

public import GIMachine.Quartic.Affine.Nonunit.Visible

@[expose] public section

/-!
# Basis vectors, visible coordinates and optional solutions

The image of a basis vector in its own basis is a unit row. This gives
the source table needed for a linear solve in that basis, even when
the given ambient representation has redundant coordinates.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra Formula Elimination

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    (b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (V a))

theorem basis_width (hn : Num Γ n) :
    Num Γ (fun a => (Coordinates.fromBasis (b a)).tests.length) :=
  hn.congr fun _ => by rw [Coordinates.fromBasis,List.length_map,List.length_finRange]

theorem basis_row (i : ∀ a, Fin (n a)) (hp : Num Γ p) (hn : Num Γ n)
    (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (b a (i a))) := by
  let xs := fun a => List.finRange (n a)
  let k := fun a => (xs a).length
  let v := fun a j => (b a).coord j (b a (i a))
  have len : Num Γ k := hn.congr fun _ => List.length_finRange.symm
  have hv : Coeff (Γ.bindFin k) (fun z => v z.1 ((xs z.1).get z.2)) := by
    apply (Coeff.iteEq (hi.liftFin k) (Num.finIndex Γ k)
      (Coeff.one (hp.liftFin k)) (Coeff.zero _ _)).congr
    intro z
    simp only [v,xs,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,
      List.get_eq_getElem,List.getElem_finRange,← Fin.val_inj,Fin.val_cast,eq_comm]
  apply (Coeff.write_vector (cs := xs) (v := v) len hv).congr
  intro a
  simp only [row,values,Coordinates.fromBasis,List.map_map,Function.comp_def]
  rfl

theorem basis_rows (hp : Num Γ p) (hn : Num Γ n) :
    Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests (Coordinates.fromBasis (b a)).gens) := by
  let xs := fun a => List.finRange (n a)
  let k := fun a => (xs a).length
  have len : Num Γ k := hn.congr fun _ => List.length_finRange.symm
  have hi : Num (Γ.bindFin k) (fun z => ((xs z.1).get z.2).val) :=
    (Num.finIndex Γ k).congr fun z => by
      simp only [xs,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  have h := basis_row (α := Σ a, Fin (k a)) (Γ := Γ.bindFin k)
    (n := fun z => n z.1) (p := fun z => p z.1) (V := fun z => V z.1)
    (fun z => b z.1) (fun z => (xs z.1).get z.2)
    (hp.liftFin k) (hn.liftFin k) hi
  exact map_rows (p := p) (V := V) (I := fun a => Fin (n a)) (l := xs)
    (cs := fun a => (Coordinates.fromBasis (b a)).tests) (fun a => b a) len h

theorem default_zero (cs : ∀ a, List (V a →ₗ[ZMod (p a)] ZMod (p a)))
    (z : ∀ a, Option (V a)) (hc : Num Γ (fun a => (cs a).length))
    (hz : Word Γ (fun a => Elimination.result (cs a) (z a))) :
    Word Γ (fun a => row (cs a) ((z a).getD 0)) := by
  apply (hz.iteTop (hz.drop (Num.const _ 1)) (zero_row cs hc)).congr
  intro a
  cases z a <;> rfl

namespace Visible

variable {A : α → Type} [∀ a, Ring (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    {c : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (A a)} (h : Visible Γ c)
include h

theorem basis :
    Word Γ (fun a => rows (Coordinates.fromBasis (c a)).tests (Coordinates.fromBasis (c a)).gens) :=
  basis_rows c h.prime h.size

theorem entry (i : ∀ a, Fin (n a)) (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => row (Coordinates.fromBasis (c a)).tests (c a (i a))) :=
  basis_row c i h.prime h.size hi

end Visible
end GI.RAM.Quartic.Nonunit
