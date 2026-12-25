module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Budget
public import GIMachine.Quartic.Affine.Operators.Rank
public import GIMachine.Quartic.Elimination.Result

@[expose] public section

/-!
# The measured input of the intertwiner

Each side of the list of pairs occupies one row table. The same
index reads the two corresponding operators, including repeated
ones. Rank-one spanning operators are generated from the original
coordinate table. The dimensions and budgets are computed even
for an empty equation list.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Intertwiner

open Module GI.FiniteAlgebra
open GI.RAM.Quartic GI.RAM.Formula
open GI.RAM.First.Image

structure Input {α : Type} (Γ : Context α) {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, FiniteDimensional (ZMod (p i)) (V i)]
    (a : ∀ i, Coordinates (ZMod (p i)) (V i))
    (l : ∀ i, List (End (ZMod (p i)) (V i) × End (ZMod (p i)) (V i))) : Prop where
  prime : Num Γ p
  probes : Num Γ (fun i => (a i).tests.length)
  vectors : Word Γ (fun i => Elimination.rows (a i).tests (a i).gens)
  left : Word Γ (fun i => Elimination.rows (a i).endomorphisms.tests ((l i).map Prod.fst))
  right : Word Γ (fun i => Elimination.rows (a i).endomorphisms.tests ((l i).map Prod.snd))

namespace Input

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, FiniteDimensional (ZMod (p i)) (V i)]
    {a : ∀ i, Coordinates (ZMod (p i)) (V i)}
    {l : ∀ i, List (End (ZMod (p i)) (V i) × End (ZMod (p i)) (V i))} (h : Input Γ a l)

include h

theorem liftFin (n : α → ℕ) :
    Input (Γ.bindFin n) (p := fun z => p z.1) (V := fun z => V z.1)
      (fun z => a z.1) (fun z => l z.1) :=
  ⟨h.prime.liftFin n,h.probes.liftFin n,h.vectors.liftFin n,h.left.liftFin n,h.right.liftFin n⟩

theorem size : Num Γ (fun i => (l i).length) :=
  (Elimination.count h.left).congr fun _ => List.length_map _

theorem width_num : Num Γ (fun i => width (a i)) :=
  (Elimination.count h.vectors).mul h.probes

theorem cols : Num Γ (fun i => (a i).endomorphisms.tests.length) :=
  h.width_num.congr fun i => (columns (a i)).symm

theorem test_count : Num Γ (fun i => (checks (a i) (l i)).length) :=
  (h.size.mul h.cols).congr fun i => (count (a i) (l i)).symm

theorem row_budget : Num Γ (fun i => rowBudget (width (a i)) (l i).length) := by
  let c := Num.const Γ
  have w := h.width_num
  exact ((((c 5).mul w).add (c 3)).mul (h.size.mul w)).add ((((c 7).mul w).add (c 3)).mul w)

theorem kernel_space : Num Γ (fun i =>
    Elimination.bound (p i) (width (a i)) ((l i).length * width (a i)) (width (a i))) :=
  Elimination.bound_num h.prime h.width_num (h.size.mul h.width_num) h.width_num

theorem extraction_space : Num Γ (fun i =>
    Elimination.bound (p i) (width (a i)) (width (a i)) (width (a i))) :=
  Elimination.bound_num h.prime h.width_num h.width_num h.width_num

theorem generators_word : Word Γ (fun i =>
    Elimination.rows (a i).endomorphisms.tests (a i).endomorphisms.gens) :=
  Operators.Full.generators a h.prime h.probes h.vectors

theorem read (f : ∀ i, End (ZMod (p i)) (V i) × End (ZMod (p i)) (V i) → End (ZMod (p i)) (V i))
    (hf : Word Γ (fun i => Elimination.rows (a i).endomorphisms.tests ((l i).map (f i)))) :
    Word (Γ.bindFin fun i => (l i).length) (fun z =>
      Elimination.row (a z.1).endomorphisms.tests (f z.1 ((l z.1).get z.2))) := by
  let n := fun i => (l i).length
  let j := fun z : Σ i, Fin (n i) => Fin.cast (List.length_map (f := f z.1)).symm z.2
  have v := Elimination.row_at (Γ := Γ.bindFin n) (p := fun z => p z.1)
    (V := fun z => End (ZMod (p z.1)) (V z.1)) (cs := fun z => (a z.1).endomorphisms.tests)
    (xs := fun z => (l z.1).map (f z.1)) (i := j) (h.cols.liftFin n)
    (hf.liftFin n) (Num.finIndex Γ n)
  apply v.congr
  intro z
  simp only [j,List.get_eq_getElem,List.getElem_map,Fin.val_cast]

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Intertwiner
