module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Roster.Fibers

@[expose] public section

/-!
# A generator block consists of all local singletons followed by all ordered swaps
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α} {x : α → Cell}

theorem Access.singles (h : Access Γ x) (z : ∀ i, (x i).X) (hz : Site Γ x z) :
    PermList Γ (fun i => ((x i).D.localList (z i)).map
      (fun c => (x i).amb ((x i).Y.single (z i) c))) := by
  have w := h.weaken (under Γ fun i => ((x i).D.localList (z i)).length)
  exact Atom.Probe.mapTables (l := fun i => (x i).D.localList (z i))
    (fun i c => (x i).amb ((x i).Y.single (z i) c)) (h.length (here Γ) z hz)
    (w.table (w.single (fun i => z i.1) (fun i => ((x i.1).D.localList (z i.1)).get i.2)
      (hz.liftFin _) (allEntries z)))

theorem Access.swapRow (h : Access Γ x) (z : ∀ i, (x i).X)
    (hn : ∀ i, ¬ (x i).Y.letter ((x i).Y.color (z i))) (l : Fiber Γ x z)
    (a : ∀ i, line (x i) (z i)) (ha : Site Γ x (fun i => (a i).val)) :
    PermList Γ (fun i => (fiber (x i) (z i)).map
      (fun c => (x i).amb (switch (x i) (z i) (hn i) (a i) c))) := by
  have w := h.weaken (under Γ fun i => (fiber (x i) (z i)).length)
  exact Atom.Probe.mapTables (l := fun i => fiber (x i) (z i))
    (fun i c => (x i).amb (switch (x i) (z i) (hn i) (a i) c)) (Fiber.count l)
    (w.table (w.transposition (fun i => z i.1) (fun i => hn i.1)
      (fun i => a i.1) (fun i => (fiber (x i.1) (z i.1)).get i.2)
      (ha.liftFin _) (Fiber.sites l)))

theorem Access.swaps (h : Access Γ x) (z : ∀ i, (x i).X)
    (hn : ∀ i, ¬ (x i).Y.letter ((x i).Y.color (z i))) (l : Fiber Γ x z) :
    PermList Γ (fun i => ((x i).Y.fiberList ((x i).Y.color (z i)) (x i).D.positions).map
      (x i).amb) := by
  have w := h.weaken (under Γ fun i => (fiber (x i) (z i)).length)
  have b := w.swapRow (fun i => z i.1) (fun i => hn i.1)
    (Fiber.lift l _) (fun i => (fiber (x i.1) (z i.1)).get i.2) (Fiber.sites l)
  have p := Atom.Probe.collect (l := fun i => fiber (x i) (z i))
    (fun i a => (fiber (x i) (z i)).map
      (fun c => (x i).amb (switch (x i) (z i) (hn i) a c))) (Fiber.count l) b
  apply Word.congr p
  intro i
  simp only [Layout.fiberList,dite_eq_right (hn i),GI.Position.Batches.Mixed.Roster.swaps,
    List.map_map,List.map_flatMap,Function.comp_def]

theorem Source.block (h : Source Γ x) (z : ∀ i, (x i).X) (hz : Site Γ x z) :
    PermList Γ (fun i => (((x i).D.localList (z i)).map ((x i).Y.single (z i)) ++
      (x i).Y.fiberList ((x i).Y.color (z i)) (x i).D.positions).map (x i).amb) := by
  have u := h.toAccess.singles z hz
  have v := h.toAccess.swaps z (fun i => h.plain i (z i)) (h.toAccess.readFiber z hz)
  apply Word.congr (u.append v)
  intro i
  simp only [List.map_append,List.map_map,Function.comp_def]

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header
