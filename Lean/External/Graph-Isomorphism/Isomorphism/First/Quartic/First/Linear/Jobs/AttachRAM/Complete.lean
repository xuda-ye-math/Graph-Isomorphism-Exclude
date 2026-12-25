module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Independent

@[expose] public section

/-!
# The completed right coset in the synchronized chart

Each displayed generator is multiplied by the displayed representative
before lifting. Lifting a generator by itself would not be justified:
only the whole coset is known to match the projected table.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Affine.Chart

namespace Query

variable (q : Query) (c : GeneratorCoset q.Top)

abbrev MatchesCoset := ∀ z ∈ c.solutions, q.topFits z
abbrev completed (h : q.a.gate) :=
  q.child.problem.restored q.a.system q.a.base q.a.cells h.1 c
abbrev delta (g : q.Top) := q.fill (g*c.rep) * (q.fill c.rep)⁻¹

theorem representative_fits (h : q.MatchesCoset c) : q.topFits c.rep :=
  h c.rep (mem_rightSet_self _ _)

theorem product_fits (h : q.MatchesCoset c) (i : Fin c.generators.length) :
    q.topFits (c.generators.get i * c.rep) :=
  h _ ((mul_mem_rightSet _ _ _).mpr (Subgroup.subset_closure (List.get_mem _ _)))

theorem completed_eq (h : q.a.gate) :
    (q.completed c h).generators.map q.chart =
      c.generators.map (fun g => q.chart (q.delta c g)) ++
        (q.independent h c.rep).map q.chart := by
  dsimp only [completed,GI.Vector.Homogeneous.Relative.restored,GI.Abelian.Types.complete]
  rw [List.map_append,List.map_map]
  rfl

end Query

namespace Data

variable {α : Type} {Γ : Formula.Context α} {x : α → Query} (h : Data Γ x)

include h

variable (valid : ∀ a, (x a).a.gate)
    (c : ∀ a, GeneratorCoset (x a).Top)
    (fit : ∀ a, (x a).MatchesCoset (c a))
    (hc : Word Γ (fun a => Pullback.coset (x a).Top.subtype (c a)))

include valid fit hc

theorem pivot : Scan.Table Γ (fun a => (x a).chart ((x a).fill (c a).rep)) :=
  h.fill valid (fun a => (c a).rep)
    (Pullback.parts (fun a => (x a).Top.subtype) c h.jointDegree hc).2
    (fun a => (x a).representative_fits (c a) (fit a))

set_option maxHeartbeats 2400000 in
theorem differences :
    PermList Γ (fun a => (c a).generators.map (fun g => (x a).chart ((x a).delta (c a) g))) := by
  let l := fun a => (c a).generators
  let n := fun a => (l a).length
  obtain ⟨gens,rep⟩ := Pullback.parts (fun a => (x a).Top.subtype) c h.jointDegree hc
  let z := fun t : Σ a, Fin (n a) => (l t.1).get t.2 * (c t.1).rep
  have steps : Scan.Table (Γ.bindFin n) (fun t => (z t).val) :=
    (Atom.Probe.entries (l := l) (f := fun a => (x a).Top.subtype) gens h.jointDegree).mul
      (rep.liftFin n) (h.jointDegree.liftFin n)
  have lifted := (h.liftFin n).fill (fun t => valid t.1) z steps
    (fun t => (x t.1).product_fits (c t.1) (fit t.1) t.2)
  have back := ((h.pivot valid c fit hc).inv h.chartDegree).liftFin n
  refine Atom.Probe.mapTables (n := fun a => (x a).chartDegree) (l := l)
    (fun a g => (x a).chart ((x a).delta (c a) g))
    (Atom.Probe.count (l := l) (f := fun a => (x a).Top.subtype) gens) ?_
  apply Word.congr (lifted.mul back (h.chartDegree.liftFin n))
  intro t
  let q := x t.1
  let u := q.fill (z t)
  let v := q.fill (c t.1).rep
  have eq := (map_mul q.chart u v⁻¹).trans
    (congrArg (q.chart u * ·) (map_inv q.chart v))
  exact congrArg (Codec.permutation q.chartDegree).put eq.symm

theorem completedGens : PermList Γ (fun a =>
    ((x a).completed (c a) (valid a)).generators.map (x a).chart) := by
  have left := h.differences valid c fit hc
  have right := h.independent valid (fun a => (c a).rep)
    (Pullback.parts (fun a => (x a).Top.subtype) c h.jointDegree hc).2
    (fun a => (x a).representative_fits (c a) (fit a))
  exact Word.congr (left.append right) (fun a =>
    congrArg (Codec.permutation _).list.put ((x a).completed_eq (c a) (valid a)).symm)

theorem completed : Word Γ (fun a =>
    Pullback.coset (x a).chart ((x a).completed (c a) (valid a))) :=
  Word.append (h.completedGens valid c fit hc) (h.pivot valid c fit hc)

end Data

end GI.Quartic.Large.Linear.Jobs.Join
