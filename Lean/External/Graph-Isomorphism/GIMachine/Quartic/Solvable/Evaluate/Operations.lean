module

public import GIMachine.Quartic.Solvable.Evaluate.Action
public import GIMachine.Quartic.Solvable.Evaluate.Sift

@[expose] public section

/-!
# Composition and inversion of visible affine maps

With a right action the first factor's images must be acted on by the
second factor. Inversion requires solving the inverse map on each
spanning vector and on the displacement.
-/

noncomputable section

namespace GI.RAM.Quartic.Evaluate

open Formula First First.Atom First.Image First.Labels Aligned.Common

open GI.FiniteAlgebra

namespace Known

variable {α β : Type} {Γ : Context α} {Δ : Context β} {A : α → Action} (k : Known Γ A)
include k

theorem apply (g : ∀ i, (A i).view.G) (hg : Word Γ (fun i => (A i).matrix (g i)))
    (v : ∀ i, (A i).V) (hv : Word Γ (fun i => Elimination.row (A i).a.tests (v i))) :
    Word Γ (fun i => Elimination.row (A i).a.tests ((A i).ρ.act (g i) (v i))) :=
  Operators.eval (fun i => (A i).a) (fun i => (A i).a.tests) (fun i => (A i).ρ.act (g i))
    v k.prime k.width k.width k.basis hg hv

theorem inverse (g : ∀ i, (A i).view.G) (hg : Word Γ (fun i => (A i).matrix (g i)))
    (v : ∀ i, (A i).V) (hv : Word Γ (fun i => Elimination.row (A i).a.tests (v i))) :
    Word Γ (fun i => Elimination.row (A i).a.tests ((A i).ρ.act (g i)⁻¹ (v i))) :=
  Operators.inverse (fun i => (A i).a) (fun i => (A i).a) (fun i => (A i).ρ.equiv (g i))
    v k.prime k.width k.width k.basis hg hv

theorem product_matrix (g h : ∀ i, (A i).view.G)
    (hg : Word Γ (fun i => (A i).matrix (g i))) (hh : Word Γ (fun i => (A i).matrix (h i))) :
    Word Γ (fun i => (A i).matrix (g i * h i)) := by
  let l := fun i => (A i).a.gens.map ((A i).ρ.act (g i))
  let n := fun i => (l i).length
  have h₁ : Word Γ (fun i => Elimination.rows (A i).a.tests (l i)) := hg
  have h₂ := (k.liftFin n).apply (fun z => h z.1) (hh.liftFin n)
    (fun z => (l z.1).get z.2) (Elimination.all_rows k.width h₁)
  apply (Elimination.map_rows (l := l) (cs := fun i => (A i).a.tests)
    (fun i => (A i).ρ.act (h i)) (Elimination.count h₁) h₂).congr
  intro i
  simp only [l,Action.matrix,List.map_map]
  apply congrArg (Elimination.rows _)
  apply List.map_congr_left
  intro v _
  exact ((A i).ρ.act_mul _ _ _).symm

theorem inverse_matrix (g : ∀ i, (A i).view.G) (hg : Word Γ (fun i => (A i).matrix (g i))) :
    Word Γ (fun i => (A i).matrix (g i)⁻¹) := by
  let n := fun i => (A i).a.gens.length
  have ht := (k.liftFin n).inverse (fun z => g z.1) (hg.liftFin n)
    (fun z => (A z.1).a.gens.get z.2) (Elimination.all_rows k.width k.basis)
  exact Elimination.map_rows (l := fun i => (A i).a.gens) (cs := fun i => (A i).a.tests)
    (fun i => (A i).ρ.act (g i)⁻¹) k.count ht

theorem mul (g h : ∀ i, (A i).view.G) (hg : Word Γ (fun i => (A i).tag (g i)))
    (hh : Word Γ (fun i => (A i).tag (h i))) :
    Word Γ (fun i => (A i).tag (g i * h i)) := by
  obtain ⟨gm,gv⟩ := readPair hg
  obtain ⟨hm,hv⟩ := readPair hh
  refine writePair (k.product_matrix g h gm hm) ?_
  have h₁ := k.apply h hm (fun i => (A i).f (g i)) gv
  have h₂ : Word Γ (fun i => Elimination.row (A i).a.tests ((A i).f (h i))) := hv
  apply (Elimination.sub_row k.prime h₁ (Elimination.neg_row k.prime h₂)).congr
  intro i
  rw [sub_neg_eq_add,Action.value,(A i).law]

theorem inv (g : ∀ i, (A i).view.G) (hg : Word Γ (fun i => (A i).tag (g i))) :
    Word Γ (fun i => (A i).tag (g i)⁻¹) := by
  obtain ⟨gm,gv⟩ := readPair hg
  refine writePair (k.inverse_matrix g gm) ?_
  apply (Elimination.neg_row k.prime (k.inverse g gm (fun i => (A i).f (g i)) gv)).congr
  intro i
  rw [Action.value,(A i).inverse_offset]

theorem operations : Operations Γ (fun i => (A i).model) where
  degree := k.degree
  capacity := k.capacity
  one := k.one
  multiply Δ e r hr := (k.pull (Δ := Δ) e r hr).mul
  invert Δ e r hr := (k.pull (Δ := Δ) e r hr).inv

theorem evaluate (s : ∀ i, List (A i).view.G) (generated : ∀ i, listGroup (s i) = ⊤)
    (hp : PermList Γ (fun i => (s i).map (A i).view.act))
    (hm : Word (Γ.bindFin fun i => (s i).length)
      (fun z => (A z.1).matrix ((s z.1).get z.2)))
    (hf : Word (Γ.bindFin fun i => (s i).length)
      (fun z => (A z.1).value ((s z.1).get z.2)))
    (g : ∀ i, (A i).view.G) (hg : Scan.Table Γ (fun i => (A i).view.act (g i))) :
    Word Γ (fun i => (A i).matrix (g i)) ∧ Word Γ (fun i => (A i).value (g i)) := by
  have hx : Tagged Γ (fun i => (A i).model) s := Tagged.make hp (writePair hm hf)
  exact readPair (Evaluate.evaluate k.operations hx generated g hg)

end Known

end GI.RAM.Quartic.Evaluate
