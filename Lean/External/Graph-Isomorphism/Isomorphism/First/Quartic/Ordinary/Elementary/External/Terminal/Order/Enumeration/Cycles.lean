module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Rotation

@[expose] public section

/-!
# Enumerating the triples in one letter fiber

The three nested traversals all use the same filtered position list.
The machine writes the full ordered list of the resulting permutations.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α} {x : α → Cell}

theorem Access.cycleRow (h : Access Γ x) (z : ∀ i, (x i).X) (l : Fiber Γ x z)
    (a b : ∀ i, line (x i) (z i))
    (ha : Site Γ x (fun i => (a i).val)) (hb : Site Γ x (fun i => (b i).val)) :
    PermList Γ (fun i => (fiber (x i) (z i)).map
      (fun c => (x i).amb (turn (x i) (z i) (a i) (b i) c))) := by
  have w := h.weaken (under Γ fun i => (fiber (x i) (z i)).length)
  exact Atom.Probe.mapTables (l := fun i => fiber (x i) (z i))
    (fun i c => (x i).amb (turn (x i) (z i) (a i) (b i) c)) (Fiber.count l)
    (w.table (w.rotation (fun i => z i.1) (fun i => a i.1) (fun i => b i.1)
      (fun i => (fiber (x i.1) (z i.1)).get i.2)
      (ha.liftFin _) (hb.liftFin _) (Fiber.sites l)))

theorem Access.cycleBlock (h : Access Γ x) (z : ∀ i, (x i).X) (l : Fiber Γ x z)
    (a : ∀ i, line (x i) (z i)) (ha : Site Γ x (fun i => (a i).val)) :
    PermList Γ (fun i => (fiber (x i) (z i)).flatMap fun b =>
      (fiber (x i) (z i)).map (fun c => (x i).amb (turn (x i) (z i) (a i) b c))) := by
  have w := h.weaken (under Γ fun i => (fiber (x i) (z i)).length)
  have rows := w.cycleRow (fun i => z i.1) (Fiber.lift l _) (fun i => a i.1)
    (fun i => (fiber (x i.1) (z i.1)).get i.2) (ha.liftFin _) (Fiber.sites l)
  exact Atom.Probe.collect (l := fun i => fiber (x i) (z i))
    (fun i b => (fiber (x i) (z i)).map
      (fun c => (x i).amb (turn (x i) (z i) (a i) b c))) (Fiber.count l) rows

theorem Access.cycles (h : Access Γ x) (z : ∀ i, (x i).X)
    (hl : ∀ i, (x i).Y.letter ((x i).Y.color (z i))) (l : Fiber Γ x z) :
    PermList Γ (fun i => ((x i).Y.fiberList ((x i).Y.color (z i)) (x i).D.positions).map
      (x i).amb) := by
  have w := h.weaken (under Γ fun i => (fiber (x i) (z i)).length)
  have blocks := w.cycleBlock (fun i => z i.1) (Fiber.lift l _)
    (fun i => (fiber (x i.1) (z i.1)).get i.2) (Fiber.sites l)
  have p := Atom.Probe.collect (l := fun i => fiber (x i) (z i))
    (fun i a => (fiber (x i) (z i)).flatMap fun b =>
      (fiber (x i) (z i)).map (fun c => (x i).amb (turn (x i) (z i) a b c)))
    (Fiber.count l) blocks
  apply Word.congr p
  intro i
  simp only [Layout.fiberList,dite_eq_left (hl i),GI.Position.Batches.Mixed.Roster.cycles,
    List.map_map,List.map_flatMap,Function.comp_def]

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header
