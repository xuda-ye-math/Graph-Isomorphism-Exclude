module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Prime
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Recode
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs

@[expose] public section

/-!
# Realizing a prime-field linear question in its original numbering

The ordered generator tables are present both on the question's
faithful permutation base and on the mixed coset base. Paired
sifting identifies their elements after transport. Compression is
the same faithful membership test as in the semantic reply.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module

open Elimination

variable {α : Type} {Γ : Formula.Context α} {x : α → Request}

structure Given (Γ : Formula.Context α) (x : α → Request) : Prop where
  prime : Num Γ (fun i => (x i).p)
  degree : Num Γ (fun i => (x i).n)
  width : Num Γ (fun i => (x i).m)
  dimension : Num Γ (fun i => (x i).q.dimension)
  tables : PermList Γ (fun i => (x i).q.generators.map (x i).act)
  actual : PermList Γ (fun i => (x i).q.generators.map (x i).u)
  source : Word Γ (fun i => rows (x i).c.tests (x i).q.source)
  target : Word Γ (fun i => rows (x i).c.tests (x i).q.target)
  matrices : Word (Γ.bindFin fun i => (x i).q.generators.length)
    (fun z => rows (x z.1).c.tests ((x z.1).images ((x z.1).q.generators.get z.2)))

namespace Given

variable (h : Given Γ x)
include h

theorem count : Num Γ (fun i => (x i).q.generators.length) :=
  Atom.Probe.count (l := fun i => (x i).q.generators) (f := fun i => (x i).act) h.tables

theorem coefficients : Word Γ (fun i => (x i).job.matrices) := by
  have hm : Word (Γ.bindFin fun i => (x i).q.generators.length)
      (fun z => (x z.1).job.rows ((x z.1).job.images ((x z.1).q.generators.get z.2))) :=
    h.matrices.congr fun z => ((x z.1).matrix _).symm
  have ht := Restrict.flatMap_word (l := fun i => (x i).q.generators)
    (f := fun i g => (x i).job.rows ((x i).job.images g)) h.count hm
  apply (h.count.put.append ht).congr
  intro i
  let g : (x i).G → List (List ℕ) := fun a => ((x i).job.images a).map (x i).job.values
  change _ = Codec.nat.put ((x i).q.generators.map g).length ++
    ((x i).q.generators.map g).flatMap Codec.nat.list.list.put
  rw [List.length_map,List.flatMap_map]
  rfl

theorem prepared : Input Γ (fun i => (x i).job) := by
  refine ⟨⟨h.prime,h.degree,?_,h.tables,?_,h.coefficients⟩,?_,?_⟩
  · exact (Nonunit.basis_width (fun i => (x i).q.basis) h.dimension).congr
      (fun i => congrArg List.length (x i).tests.symm)
  · apply (Nonunit.basis_rows (fun i => (x i).q.basis) h.prime h.dimension).congr
    intro i
    exact congrArg₂ (Elimination.rows (V := (x i).V) (p := (x i).p)) (x i).tests.symm (x i).gens.symm
  · apply h.source.congr
    intro i
    exact congrArg₂ (Elimination.rows (V := (x i).V) (p := (x i).p)) (x i).tests.symm (x i).source.symm
  · apply h.target.congr
    intro i
    exact congrArg₂ (Elimination.rows (V := (x i).V) (p := (x i).p)) (x i).tests.symm (x i).target.symm

theorem convert :
    EqualizerRAM.Convert Γ (fun i => (x i).act) (fun i => (x i).u) :=
  SelectionRAM.recode _ _ (fun i => (x i).job.faithful) (fun i => (x i).faithful)
    (fun i => (x i).q.generators) (fun i => (x i).q.generated) h.degree h.width h.tables h.actual

theorem serve (run : Serves) :
    Word Γ (fun i => Pullback.reply (x i).u ((x i).q.effective (x i).d).answer) := by
  have hr : Word Γ (fun i => Pullback.reply (x i).act (x i).job.run.answer) :=
    run (fun i => (x i).job) h.prepared
  exact GI.RAM.QuarticProjection.Cyclic.shorten (fun i => (x i).u)
    (fun i => (x i).faithful) (fun i => Sift.fastMember (x i).q.faithful (x i).q.points)
    (fun i => Sift.fastMember_correct _ (x i).q.injective _ (x i).q.complete)
    (fun i => (x i).job.run.answer) h.width (h.convert.reply _ hr)

end Given
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

