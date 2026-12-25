module

public import Isomorphism.LogSquared.InnerRAM.Result

@[expose] public section

/-! # Computing an orbit trial from the images of the action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.InnerRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



structure Ready {α : Type} (Γ : Context α) (T : α → Test) : Prop where
  degree : Num Γ (fun i => (T i).a.n)
  gens : PermList Γ (fun i => (T i).s.map (T i).a.act)
  translate : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ r : ∀ i, (T (e i)).a.G, Scan.Table Δ (fun i => (T (e i)).a.act (r i)) →
      Scan.Table Δ (fun i => (T (e i)).a.act ((T (e i)).change (r i)))

namespace Ready

variable {α : Type} {Γ : Context α} {T : α → Test} (h : Ready Γ T)
include h

theorem lift (k : α → ℕ) : Ready (Γ.bindFin k) (fun i => T i.1) := by
  refine ⟨h.degree.liftFin k,h.gens.liftFin k,?_⟩
  intro β Δ e inc
  exact h.translate (e := fun j => (e j).1)
    ⟨fun a => inc.port (some a),fun a i => inc.value (some a) i⟩

theorem trial (x y : ∀ i, (T i).a.X)
    (hx : Num Γ (fun i => ((T i).a.e (x i)).val))
    (hy : Num Γ (fun i => ((T i).a.e (y i)).val)) :
    PermList Γ (fun i => ((T i).attempt (x i) (y i)).toList.map (T i).a.act) := by
  let a := fun i => (T i).a
  let s := fun i => (T i).s
  let r := fun i => Sift.orbitReps (a i).D.ρ (x i) (s i)
  let k := fun i => (r i).length
  have hq := Probe.orbit a s x h.degree h.gens hx
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have ht := h.translate inc (fun z => (r z.1).get z.2) (Probe.read a r h.degree hq)
  have mapped : PermList Γ (fun i => ((r i).map (T i).change).map (a i).act) := by
    apply Word.congr (Probe.mapTables (l := r)
      (fun i g => (a i).act ((T i).change g)) (Probe.length a r hq) ht)
    intro i
    simp only [List.map_map,Function.comp_def]
    rfl
  refine Probe.seek a s (fun _ => 1) (fun i => (T i).line (x i) (y i))
    h.degree h.gens ?_ ?_ ?_
  · apply Word.congr (Scan.Table.identity h.degree)
    intro i
    simp only [map_one,a]
  · apply Word.congr (Probe.images a r x h.degree hq hx)
    intro i
    simp only [Test.line,List.map_map,Function.comp_def]
    rfl
  apply Word.congr (Probe.images a (fun i => (r i).map (T i).change) y h.degree mapped hy)
  intro i
  simp only [Test.line,List.map_map,Function.comp_def]
  rfl

end Ready

end GI.LogSquared.InnerRAM
end
