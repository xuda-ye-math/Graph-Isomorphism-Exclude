module

public import GIMachine.Quartic.Affine.Operators.Saturate
public import GIReduce.Vector.Affine.Cuts.Basis
public import GITheory.Algebra.Finite.Solvable.Conjugation

@[expose] public section

/-!
# From generator image tables to the actual operator basis

The inverse action on each input row is recovered by elimination.
The generator order and then the inverse generator order are preserved,
including repeated generators. The final basis is the one obtained by
reducing the saturated rows one last time.
-/

namespace GI.RAM.Quartic.Operators

open Formula GI.FiniteAlgebra Elimination

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {G V : α → Type} [∀ i, Group (G i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    (ρ : ∀ i, LinearRight (ZMod (p i)) (G i) (V i))
    (a : ∀ i, Coordinates (ZMod (p i)) (V i))
    (hp : Num Γ p) (ha : Num Γ (fun i => (a i).tests.length))
    (hb : Word Γ (fun i => rows (a i).tests (a i).gens))

include hp ha hb in
set_option maxHeartbeats 800000 in
theorem inv_element (g : ∀ i, G i)
    (hg : Word Γ (fun i => rows (a i).tests ((a i).gens.map ((ρ i).act (g i))))) :
    Word Γ (fun i => row ((ρ i).opTests (a i)) ((ρ i).element (g i)⁻¹)) := by
  let n := fun i => (a i).gens.length
  have he := inverse (Γ := Γ.bindFin n) (p := fun z => p z.1)
    (V := fun z => V z.1) (W := fun z => V z.1)
    (fun z => a z.1) (fun z => a z.1) (fun z => (ρ z.1).equiv (g z.1))
    (fun z => (a z.1).gens.get z.2)
    (hp.liftFin n) (ha.liftFin n) (ha.liftFin n) (hb.liftFin n) (hg.liftFin n) (all_rows ha hb)
  apply pack ρ a (fun i => (ρ i).element (g i)⁻¹) ha
  exact map_rows (l := fun i => (a i).gens) (cs := fun i => (a i).tests)
    (fun i => (ρ i).act (g i)⁻¹) (count hb) he

variable (s : ∀ i, List (G i)) (hs : Num Γ (fun i => (s i).length))
    (hg : Word (Γ.bindFin fun i => (s i).length)
      (fun z => rows (a z.1).tests ((a z.1).gens.map ((ρ z.1).act ((s z.1).get z.2)))))

include hp ha hb hs hg in
theorem elements :
    Word Γ (fun i => rows ((ρ i).opTests (a i))
      (((s i) ++ (s i).map Inv.inv).map (ρ i).element)) := by
  let n := fun i => (s i).length
  let g := fun z : Σ i, Fin (n i) => (s z.1).get z.2
  let cs := fun i => (ρ i).opTests (a i)
  have hf := pack (Γ := Γ.bindFin n) (p := fun z => p z.1)
    (G := fun z => G z.1) (V := fun z => V z.1)
    (fun z => ρ z.1) (fun z => a z.1) (fun z => (ρ z.1).element (g z)) (ha.liftFin n) hg
  have hi := inv_element (Γ := Γ.bindFin n) (p := fun z => p z.1)
    (G := fun z => G z.1) (V := fun z => V z.1)
    (fun z => ρ z.1) (fun z => a z.1) (hp.liftFin n) (ha.liftFin n) (hb.liftFin n) g hg
  have left := map_rows (cs := cs) (l := s) (fun i => (ρ i).element) hs hf
  have right := map_rows (cs := cs) (l := s) (fun i t => (ρ i).element t⁻¹) hs hi
  apply (append_rows left right).congr
  intro i
  rw [List.map_append,List.map_map]
  rfl

include hp ha hb hs hg in
theorem generators [∀ i, Module.Finite (ZMod (p i)) (V i)] (h : ∀ i, listGroup (s i) = ⊤) :
    Word Γ (fun i => rows ((ρ i).opTests (a i))
      ((ρ i).opCoordinates (s i) (a i) (h i)).gens) := by
  let xs := fun i => ((s i) ++ (s i).map Inv.inv).map (ρ i).element
  apply (saturate_word ρ a xs hp ha hb (elements ρ a hp ha hb s hs hg)).congr
  intro i
  simp only [xs,List.map_map]
  rfl

include hp ha hb in
theorem basis :
    Word Γ (fun i => rows (a i).tests ((List.finRange (a i).dimension).map (a i).elimBasis)) := by
  apply (Elimination.echelon (fun i => (a i).tests) (fun i => (a i).gens) hp ha hb).congr
  intro i
  rw [show ⇑(a i).elimBasis = _ from funext (a i).elimBasis_apply]
  unfold Coordinates.dimension
  rw [List.map_get_finRange]

end GI.RAM.Quartic.Operators
