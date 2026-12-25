module

public import GIMachine.Quartic.Affine.Nonunit.Embedding

@[expose] public section

/-!
# Changing between spanning probes and the elimination basis

The basis table is measured in the original probes. Solving against
that table gives coefficients in the basis. Evaluating the identity
in the other direction recovers the original probes.
-/

noncomputable section

namespace GI.RAM.Quartic.Operators

open Module GI.FiniteAlgebra Formula Elimination

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    (c : ∀ a, Coordinates (ZMod (p a)) (V a))
    (b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (V a))
    (hp : Num Γ p) (hc : Num Γ (fun a => (c a).tests.length)) (hn : Num Γ n)
    (hb : Word Γ (fun a => rows (c a).tests ((List.finRange (n a)).map (b a))))

include hp hc hn hb

theorem toBasis (v : ∀ a, V a) (hv : Word Γ (fun a => row (c a).tests (v a))) :
    Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (v a)) := by
  refine Nonunit.pull (fun _ => LinearMap.id) c b hp hc hn ?_ (fun _ => fun _ _ h => h) v hv
  apply hb.congr
  intro a
  simp only [Coordinates.fromBasis,List.map_map,LinearMap.id_apply,Function.comp_def]

theorem fromBasis (v : ∀ a, V a)
    (hv : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (v a))) :
    Word Γ (fun a => row (c a).tests (v a)) := by
  refine Nonunit.push (fun _ => LinearMap.id) c b hp hc hn ?_ v hv
  apply hb.congr
  intro a
  simp only [Coordinates.fromBasis,List.map_map,LinearMap.id_apply,Function.comp_def]

theorem toBasisRows (xs : ∀ a, List (V a))
    (hx : Word Γ (fun a => rows (c a).tests (xs a))) :
    Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests (xs a)) := by
  let k := fun a => (xs a).length
  have h := toBasis (p := fun z : Σ a, Fin (k a) => p z.1) (n := fun z => n z.1)
    (V := fun z => V z.1) (fun z => c z.1) (fun z => b z.1)
    (hp.liftFin k) (hc.liftFin k) (hn.liftFin k) (hb.liftFin k)
    (fun z => (xs z.1).get z.2) (all_rows (p := p) (V := V) (xs := xs)
      (cs := fun a => (c a).tests) hc hx)
  apply (map_rows (p := p) (V := V) (I := V) (l := xs) (cs := fun a => (Coordinates.fromBasis (b a)).tests)
    (fun _ => id) (count (p := p) (V := V) (xs := xs) (cs := fun a => (c a).tests) hx) h).congr
  intro a
  rw [List.map_id]

theorem fromBasisRows (xs : ∀ a, List (V a))
    (hx : Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests (xs a))) :
    Word Γ (fun a => rows (c a).tests (xs a)) := by
  let k := fun a => (xs a).length
  have h := fromBasis (p := fun z : Σ a, Fin (k a) => p z.1) (n := fun z => n z.1)
    (V := fun z => V z.1) (fun z => c z.1) (fun z => b z.1)
    (hp.liftFin k) (hc.liftFin k) (hn.liftFin k) (hb.liftFin k)
    (fun z => (xs z.1).get z.2) (all_rows (p := p) (V := V) (xs := xs)
      (cs := fun a => (Coordinates.fromBasis (b a)).tests) (Nonunit.basis_width b hn) hx)
  apply (map_rows (p := p) (V := V) (I := V) (l := xs) (cs := fun a => (c a).tests)
    (fun _ => id) (count (p := p) (V := V) (xs := xs)
      (cs := fun a => (Coordinates.fromBasis (b a)).tests) hx) h).congr
  intro a
  rw [List.map_id]

end GI.RAM.Quartic.Operators
