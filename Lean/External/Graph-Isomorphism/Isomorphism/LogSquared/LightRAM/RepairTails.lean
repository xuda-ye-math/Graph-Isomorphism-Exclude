module

public import Isomorphism.LogSquared.LightRAM.RepairKernel

@[expose] public section

/-!
# Coset representatives of the product with the small-support kernel

The slot count controls the orbit traversal. No index or coset
transversal is an input to the machine.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM.Repair

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

namespace Patch

variable (t : Patch)

abbrev combined := t.ks ++ t.C.generators
abbrev cap := 2^(245*t.x.N.degree)

theorem index : (listGroup t.combined).index ≤ t.cap := by
  rw [combined,listGroup_append,ks,t.D.compute_correct _ _ t.x.N.R.complete (internal_generated _)]
  exact t.C.index

end Patch

variable {aux : GI.RAM.Auxiliary.SingleExponential.Solver} {α β : Type} {Γ : Formula.Context α} {t : α → Patch}

namespace Data

variable (h : Data aux Γ t)
include h

theorem cap : Num Γ (fun i => (t i).cap) :=
  (Cap.fixed_power h.visible.display.power 245).congr fun i => by
    rw [← pow_mul,Nat.mul_comm (Cover.board (t i).x.x).n]

theorem combined : PermList Γ (fun i => (t i).combined.map (t i).u) :=
  Word.congr (h.kernel.append h.selected)
    fun _ => congrArg (Codec.permutation _).list.put (List.map_append ..).symm

theorem tails : PermList Γ (fun i => (t i).tails.map (t i).u) := by
  have hm : GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => cosets (listGroup (t i).combined))
      (fun _ => QuotientGroup.mk 1) (fun i => (t i).u) :=
    SelectionRAM.coset_matches (fun i => (t i).u) (fun i => (t i).faithful)
      (fun i => (t i).combined) h.degree h.combined
  exact Solvable.Selection.tails_word (fun i => listGroup (t i).combined)
    (fun i => (t i).u) (fun i => (t i).s)
    (fun i => Sift.fastMember (t i).D.action (t i).ps (t i).combined)
    (fun i => Sift.fastMember_correct _ (t i).D.injective _ (t i).D.complete (t i).combined)
    h.degree h.cap h.gens (fun i => (t i).index) hm

end Data
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM.Repair
