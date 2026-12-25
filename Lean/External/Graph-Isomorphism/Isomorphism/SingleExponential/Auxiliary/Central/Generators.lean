module

public import Isomorphism.SingleExponential.Auxiliary.Central.Correction
public import GIMachine.First.Atom.Grow.Closure

@[expose] public section

/-!
# Ordered generators carrying signed matrices

The original input table remains available throughout. Its lifts need
only match the labels up to an arbitrary scalar. Every generated row in
the second table is already signed, including after conjugation by an
inverse generator.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches

open scoped commutatorElement

structure Given {α : Type} (Γ : Formula.Context α) (P : α → Problem)
    (s : ∀ i, List (P i).v.G) (u : ∀ i, (P i).v.G → (P i).s.operators) : Prop where
  space : Visible Γ (fun i => (P i).s)
  degree : Num Γ (fun i => (P i).v.n)
  labels : PermList Γ (fun i => (s i).map (P i).v.act)
  valid : ∀ i g, Model.Matches (P i).ρ g (u i g)
  entries : Word (Γ.bindFin fun i => (s i).length)
    (fun z => (P z.1).s.op (u z.1 ((s z.1).get z.2)))

namespace Given

variable {α : Type} {Γ : Formula.Context α} {P : α → Problem}
    {s t : ∀ i, List (P i).v.G} {u : ∀ i, (P i).v.G → (P i).s.operators}
    (a : Given Γ P s u)

include a

theorem pull {β : Type} {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ k i, Δ.val (r k) i = Γ.val k (e i)) :
    Given Δ (fun i => P (e i)) (fun i => s (e i)) (fun i => u (e i)) where
  space := a.space.pull e r hr
  degree := a.degree.pull e r hr
  labels := Word.pull a.labels e r hr
  valid i := a.valid (e i)
  entries := by
    apply a.entries.pull (Δ := Δ.bindFin fun i => (s (e i)).length)
      (fun z => ⟨e z.1,z.2⟩) (Option.map r)
    rintro (_|k) z
    · rfl
    · exact hr k z.1

theorem liftFin (m : α → ℕ) :
    Given (Γ.bindFin m) (fun z => P z.1) (fun z => s z.1) (fun z => u z.1) :=
  a.pull Sigma.fst some (fun _ _ => rfl)

theorem count : Num Γ (fun i => (s i).length) :=
  Atom.Probe.length (fun i => (P i).v) s a.labels

theorem operations : Evaluate.Operations Γ (fun i => (P i).model) :=
  Problem.operations (P := P) a.space a.degree

theorem brackets :
    Evaluate.Tagged Γ (fun i => (P i).model)
      (fun i => NormalList.commutators (s i) (s i)) := by
  constructor
  · apply Word.congr (a.labels.commutators a.labels a.degree)
    intro i
    exact congrArg (Codec.permutation (P i).v.n).list.put
      (Atom.Grow.commutators_map (P i).v.act (s i) (s i)).symm
  let m := fun i => (s i).length
  let n := fun z : Σ i, Fin (m i) => m z.1
  have b := a.liftFin m
  have r := Problem.commutator (P := fun z : Σ i, Fin (n i) => P z.1.1)
    (b.space.liftFin n) (fun z => (s z.1.1).get z.1.2) (fun z => (s z.1.1).get z.2)
    _ _ (fun z => a.valid _ _) (fun z => a.valid _ _) (a.entries.liftFin n) b.entries
  have row := Evaluate.tags_map (M := fun z : Σ i, Fin (m i) => (P z.1).model)
    (fun z => s z.1) (fun z g => ⁅(s z.1).get z.2,g⁆) b.count r
  exact Evaluate.tags_join (M := fun i => (P i).model) s
    (fun i g => (s i).map (fun y => ⁅g,y⁆)) a.count row

theorem conjugates (b : Evaluate.Tagged Γ (fun i => (P i).model) t)
    (g : ∀ i, (P i).v.G) (v : ∀ i, (P i).s.operators)
    (gv : ∀ i, Model.Matches (P i).ρ (g i) (v i))
    (hv : Word Γ (fun i => (P i).s.op (v i))) :
    Word Γ (fun i => (P i).model.tags ((t i).map fun y => g i * y * (g i)⁻¹)) := by
  let m := fun i => (t i).length
  refine Evaluate.tags_map (M := fun i => (P i).model) t _ b.count ?_
  exact Problem.move (P := fun z : Σ i, Fin (m i) => P z.1) (a.space.liftFin m)
    (fun z => g z.1) (fun z => (t z.1).get z.2) (fun z => v z.1)
    (fun z => gv z.1) (hv.liftFin m) b.entries

theorem expanded (b : Evaluate.Tagged Γ (fun i => (P i).model) t) :
    Evaluate.Tagged Γ (fun i => (P i).model) (fun i => NormalList.expand (s i) (t i)) := by
  constructor
  · apply Word.congr (a.labels.expand b.perms a.degree)
    intro i
    exact congrArg (Codec.permutation (P i).v.n).list.put
      (Image.expand_map (P i).v.act (s i) (t i)).symm
  let m := fun i => (s i).length
  let g := fun z : Σ i, Fin (m i) => (s z.1).get z.2
  let v := fun z : Σ i, Fin (m i) => u z.1 (g z)
  have av := a.liftFin m
  have bv := b.liftFin m
  have f := av.conjugates bv g v (fun z => a.valid _ _) a.entries
  have r := av.conjugates bv (fun z => (g z)⁻¹) (fun z => (v z)⁻¹)
    (fun z => Model.Matches.inv (P z.1).one (a.valid _ _)) (av.space.opInv v a.entries)
  let block := fun i (x : (P i).v.G) => (t i).map fun y => x*y*x⁻¹
  have left := Evaluate.tags_join (M := fun i => (P i).model) s block a.count f
  have right := Evaluate.tags_join (M := fun i => (P i).model) s
    (fun i x => block i x⁻¹) a.count r
  apply (b.tags.append (left.append right)).congr
  intro i
  simp only [NormalList.expand,Sift.letters,List.flatMap_append,List.flatMap_map,
    Evaluate.Model.tags,List.map_append,Aligned.Common.fields,block]

end Given

end GI.RAM.Auxiliary.SingleExponential.Lifts
