module

public import Isomorphism.LogSquared.QuotientRAM.MapProgram
public import Isomorphism.LogSquared.CircuitRAM.Images

@[expose] public section

/-! # Forward evaluation of a quotient homomorphism by straight-line substitution -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

namespace Morphism
open GI.LogSquared.StraightLine

variable {k : ℕ} {d : Cover (Fin k)} {c} (F : Morphism c d)

def script (x : c.group) :=
  circuit (c.generators.map c.group.subtype) (c.group.subtype x)

theorem script_value (x : c.group) :
    LegalProgram c.generators.length (script x) ∧
      ∃ l, run c.generators (script x) = l ++ [x] := by
  obtain ⟨ok,t,ht⟩ := computed (c.generators.map c.group.subtype) (c.group.subtype x)
  rw [List.length_map] at ok
  have inside : c.group.subtype x ∈ listGroup (c.generators.map c.group.subtype) := by
    rw [c.generators_ambient]
    exact x.property
  rw [target,ite_eq_left inside] at ht
  exact ⟨ok,reflect c.group.subtype _ _ x Subtype.val_injective ⟨t,ht⟩⟩

def forward (x : c.group) :=
  Evaluate.output (F.pairs.map Prod.snd) (script x)

theorem maps (x : c.group) : d.project (F.forward x) = F.map (c.project x) := by
  have e : (F.pairs.map Prod.snd).map d.project =
      c.generators.map (F.map.comp c.project) := by
    rw [← F.first,List.map_map,List.map_map]
    exact List.map_congr_left (fun g hg => (F.respects g hg).symm)
  obtain ⟨l,w⟩ := replace (F.map.comp c.project) c.generators (script x) x (script_value x).2
  rw [forward,← Evaluate.output_map,e,Evaluate.output,w,List.getLastD_concat]
  rfl

theorem fits (x : c.group) :
    LegalProgram (F.pairs.map Prod.snd).length (script x) := by
  rw [List.length_map,← List.length_map (f := Prod.fst) (as := F.pairs),F.first]
  exact (script_value x).1

end Morphism

end GI.LogSquared.QuotientChief
end
