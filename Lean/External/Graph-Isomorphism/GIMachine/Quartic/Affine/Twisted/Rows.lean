module

public import GIMachine.Quartic.Affine.Twisted.Power
public import GIMachine.Quartic.Affine.Nonunit.Witness
public import GIMachine.Quartic.Affine.Operators.Flat

@[expose] public section

/-!
# The linear system for a fixed twist

For each field basis element, form the difference between right
multiplication and the Frobenius-twisted left multiplication. The probe
order agrees with the exact kernel construction used by the scan.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit.Twisted

open Module GI.FiniteAlgebra Formula Elimination

section

variable {p : ℕ} [Fact p.Prime] {L B : Type} [Field L] [Algebra (ZMod p) L]
    [Ring B] [Algebra (ZMod p) B] (φ : L →ₐ[ZMod p] B)
    (d : Coordinates (ZMod p) B) (c : Coordinates (ZMod p) L) (i : ℕ)

def probes : List (B →ₗ[ZMod p] ZMod p) :=
  (c.gens ×ˢ d.tests).map fun z => z.2.comp
    (LinearMap.mulRight (ZMod p) (φ z.1) - LinearMap.mulLeft (ZMod p) (φ (z.1 ^ (p ^ i))))

theorem tests_probes : tests (probes φ d c i) =
    GI.FiniteAlgebra.Nonunit.equations φ d c p i := by
  rw [tests,probes,List.map_map]
  rfl

theorem row_probes (x : B) : row (probes φ d c i) x =
    Coeff.vector (c.gens ×ˢ d.tests)
      (fun z => z.2 (x * φ z.1 - φ (z.1 ^ (p ^ i)) * x)) := by
  rw [row,values,probes,List.map_map]
  rfl

end

variable {α : Type} {Γ : Context α} {p n e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L B : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    [∀ a, Ring (B a)] [∀ a, Algebra (ZMod (p a)) (B a)]
    (φ : ∀ a, L a →ₐ[ZMod (p a)] B a)
    {b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (B a)}
    {c : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    (h : Visible Γ b) (g : Visible Γ c)
    (ht : Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests
      ((Coordinates.fromBasis (c a)).gens.map (φ a))))
include h g ht

theorem differences {i : α → ℕ} (hi : Num Γ i) (x : ∀ a, B a)
    (hx : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a))) :
    Word Γ (fun a => row (probes (φ a) (Coordinates.fromBasis (b a))
      (Coordinates.fromBasis (c a)) (i a)) (x a)) := by
  let xs := fun a => (Coordinates.fromBasis (c a)).gens
  let cs := fun a => (Coordinates.fromBasis (b a)).tests
  let k := fun a => (xs a).length
  let f := fun a (v : L a) (t : B a →ₗ[ZMod (p a)] ZMod (p a)) =>
    t (x a * φ a v - φ a (v ^ (p a ^ i a)) * x a)
  apply (Operators.flatten xs cs f h.width ?_).congr
  · exact fun _ => (row_probes ..).symm
  apply Coeff.write_matrix g.height
  let y := fun z : Σ a, Fin (k a) => φ z.1 ((xs z.1).get z.2)
  have hy : Word (Γ.bindFin k) (fun z => row (cs z.1) (y z)) := by
    let j := fun z : Σ a, Fin (k a) =>
      Fin.cast (List.length_map (f := ⇑(φ z.1)) (as := xs z.1)).symm z.2
    apply (row_at (h.width.liftFin k) (ht.liftFin k) (i := j) (Num.finIndex Γ k)).congr
    intro z
    simp only [y,j,xs,cs,List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  have h' := h.liftFin k
  have l := h'.mul (fun z => x z.1) y (hx.liftFin k) hy
  have r := h'.mul (fun z => y z ^ (p z.1 ^ i z.1)) (fun z => x z.1)
    (h'.frobenius y hy (hi.liftFin k)) (hx.liftFin k)
  apply (sub_row h'.prime l r).congr
  intro z
  simp only [row,values,Coeff.vector,f,y,map_pow,cs,xs]

set_option maxHeartbeats 500000 in
theorem trial {i : α → ℕ} (hi : Num Γ i) :
    Word Γ (fun a => result (Coordinates.fromBasis (b a)).tests
      (GI.FiniteAlgebra.Nonunit.witness (Coordinates.fromBasis (b a))
        (GI.FiniteAlgebra.Nonunit.rows (φ a) (Coordinates.fromBasis (b a))
          (Coordinates.fromBasis (c a)) (p a) (i a)))) := by
  let d := fun a => Coordinates.fromBasis (b a)
  let r := fun a => Coordinates.fromBasis (c a)
  let cs := fun a => probes (φ a) (d a) (r a) (i a)
  let ds := fun a => (d a).tests
  let xs := fun a => (d a).gens
  let k := fun a => (xs a).length
  have hc : Num Γ (fun a => (cs a).length) := (g.height.mul h.width).congr fun _ => by
    simp only [cs,probes,List.length_map,List.length_product,d,r]
  have hx : Word Γ (fun a => rows (cs a) (xs a)) := by
    have hv := all_rows (xs := xs) (cs := ds) h.width h.basis
    have hw := differences (Γ := Γ.bindFin k) (p := fun z => p z.1)
      (L := fun z => L z.1) (B := fun z => B z.1) (fun z => φ z.1)
      (h.liftFin k) (g.liftFin k) (ht.liftFin k) (hi.liftFin k)
      (fun z => (xs z.1).get z.2) hv
    have hm := map_rows (I := B) (l := xs) (cs := cs) (fun _ => id) h.height hw
    exact hm.congr fun _ => by rw [List.map_id]
  have hk := kernel_with cs ds xs h.prime hc h.width hx h.basis
  apply witness d (fun a => GI.FiniteAlgebra.Nonunit.rows (φ a) (d a) (r a)
    (p a) (i a)) h.width
  apply hk.congr
  intro a
  dsimp only [cs]
  rw [tests_probes]
  rfl

end GI.RAM.Quartic.Nonunit.Twisted
