module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Cycles

@[expose] public section

/-!
# Building the ordered ambient and subgroup presentations

The letter bit is tested separately on each color class. The resulting
fiber block follows the local multipliers in the given order. Subgroup
generators are read using their own supplied positions.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α} {x : α → Cell}

namespace Indexed

variable (h : Indexed Γ x)
include h

theorem outerGenerators (z : ∀ i, (x i).X) (hz : Site Γ x z) :
    PermList Γ (fun i => ((x i).Y.fiberList ((x i).Y.color (z i)) (x i).D.positions).map
      (x i).amb) := by
  let P := fun i => (x i).Y.letter ((x i).Y.color (z i)) = true
  apply cases_word (P := P) (h.letter (here Γ) z hz)
  · let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    have w := h.toAccess.weaken inc
    exact w.cycles (fun j => z (e j)) (fun j => j.property)
      (w.readFiber (fun j => z (e j)) (hz.weaken inc))
  · let e := @Subtype.val α (fun i => ¬ P i)
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    have w := h.toAccess.weaken inc
    exact w.swaps (fun j => z (e j)) (fun j => j.property)
      (w.readFiber (fun j => z (e j)) (hz.weaken inc))

theorem block (z : ∀ i, (x i).X) (hz : Site Γ x z) :
    PermList Γ (fun i => (((x i).D.localList (z i)).map ((x i).Y.single (z i)) ++
      (x i).Y.fiberList ((x i).Y.color (z i)) (x i).D.positions).map (x i).amb) := by
  apply Word.congr ((h.toAccess.singles z hz).append (h.outerGenerators z hz))
  intro i
  simp only [List.map_append,List.map_map,Function.comp_def]

theorem ambient : PermList Γ (fun i => (x i).R.ambient.map (x i).amb) := by
  have w := h.weaken (under Γ fun i => (x i).D.positions.length)
  have b := w.block (fun z => (x z.1).D.positions.get z.2) (allSites (x := x))
  have rows := Atom.Probe.collect (l := fun i => (x i).D.positions)
    (fun i z => (((x i).D.localList z).map ((x i).Y.single z) ++
      (x i).Y.fiberList ((x i).Y.color z) (x i).D.positions).map (x i).amb)
    h.count b
  apply Word.congr rows
  intro i
  apply congrArg (Codec.permutation _).list.put
  change _ = (x i).D.ambient.map (x i).amb
  rw [h.generators,Layout.generating,List.map_flatMap]

theorem actual : PermList Γ (fun i => (x i).R.actual.map (x i).act) := by
  have m := h.move (under Γ fun i => (x i).D.gens.length)
    (fun z => (x z.1).D.gens.get z.2) ⟨Sigma.snd,Num.finIndex _ _,fun _ => rfl⟩
  have tables := (h.toAccess.weaken (under Γ fun i => (x i).D.gens.length)).table m
  have rows := Atom.Probe.mapTables (l := fun i => (x i).D.gens)
    (fun i g => (x i).amb ((x i).D.map g)) h.number tables
  apply Word.congr rows
  intro i
  apply congrArg (Codec.permutation _).list.put
  change _ = ((x i).D.gens.map (x i).D.φ).map (x i).act
  rw [List.map_map]
  rfl

theorem roster : Roster Γ x := by
  refine ⟨h.toAccess.size,h.toAccess.points,h.ambient,h.actual,h.toAccess.anchors,?_,?_⟩
  · exact h.letter (under Γ fun i => (x i).size) (fun z => (x z.1).slot z.2)
      (allSlots (Γ := Γ) (x := x))
  have a := h.toAccess.weaken (under Γ fun i => (x i).size)
  exact a.same (under _ fun z => (x z.1).size) (fun j => (x j.1.1).slot j.1.2)
    (fun j => (x j.1.1).slot j.2) ((allSlots (Γ := Γ) (x := x)).liftFin _)
    (allSlots (α := Σ i, Fin (x i).size) (Γ := Γ.bindFin fun i => (x i).size)
      (x := fun z => x z.1))

theorem motion (j : ∀ i, Fin (x i).D.ambient.length)
    (hj : Num Γ (fun i => (j i).val)) :
    Motion Γ x (fun i => (x i).D.ambient.get (j i)) :=
  h.toAccess.ambientAt h.roster j hj

end Indexed

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header
