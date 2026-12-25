module

public import Isomorphism.LogSquared.FrameRAM.RegularPull
public import Isomorphism.LogSquared.CoordinateRAM.PointLockFrame

@[expose] public section

/-! # Read a marked position and its local vector from one global rank -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.LogSquared.Positions

structure Letters (v : Node) (s : CoverTable v.v.P.I) where
  vec : ∀ j, CoverTable (v.axes.V j)
  dual : ∀ j, CoverTable (v.axes.covectors j)

namespace Letters
variable {v : Node} {s : CoverTable v.v.P.I} (d : Letters v s)

def book : v.Book s.rows where
  vec := Mixed.Chart.together s.rows s.all s.unique d.vec
  dual := Mixed.Chart.together s.rows s.all s.unique d.dual
  pos := Roster.position s
  index := Roster.retrieve s

variable {I : α → Type} {V : ∀ i, I i → Type}

structure Lengths (Γ : Formula.Context α) {I : α → Type} {V : ∀ i, I i → Type}
    (m : ∀ i, CoverTable (I i)) (c : ∀ i j, CoverTable (V i j)) : Prop where
  count : Num Γ (fun i => (m i).rows.length)
  size : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, I (e i), Num Δ (fun i => Roster.rank (m (e i)) (j i)) →
      Num Δ (fun i => (c (e i) (j i)).rows.length)

variable {m : ∀ i, CoverTable (I i)} {c : ∀ i j, CoverTable (V i j)}

theorem Lengths.pull (h : Lengths Γ m c) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) :
    Lengths Δ (fun i => m (e i)) (fun i => c (e i)) := by
  refine ⟨h.count.weaken inc,?_⟩
  intro γ Ω g k
  exact h.size (e := e ∘ g) ⟨k.port ∘ inc.port,fun r z =>
    (k.value (inc.port r) z).trans (inc.value r (g z))⟩

theorem Lengths.widths (h : Lengths Γ m c) :
    Num (Γ.bindFin fun i => (m i).rows.length)
      (fun z => (c z.1 ((m z.1).rows.get z.2)).rows.length) := by
  let n := fun i => (m i).rows.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact h.size inc (fun z => (m z.1).rows.get z.2) ((Num.finIndex Γ n).congr
    fun z => (Roster.rank_at _ _).symm)

abbrev join {I' : Type} {V' : I' → Type} (l : CoverTable I') (t : ∀ i, CoverTable (V' i)) :=
  Mixed.Chart.together l.rows l.all l.unique t

theorem Lengths.total (h : Lengths Γ m c) :
    Num Γ (fun i => (join (m i) (c i)).rows.length) := by
  apply (h.count.sumFin (f := fun i j =>
    (c i ((m i).rows.get j)).rows.length) h.widths).congr
  intro i
  simp only [join,Mixed.Chart.together,List.length_flatMap,List.length_map]
  rw [← Fin.sum_ofFn]
  simp only [List.get_eq_getElem]
  rw [List.ofFn_getElem_eq_map (m i).rows (fun j => (c i j).rows.length)]

theorem Lengths.split (h : Lengths Γ m c) (y : ∀ i, Σ j, V i j)
    (hy : Num Γ (fun i => Roster.rank (join (m i) (c i)) (y i))) :
    Num Γ (fun i => Roster.rank (m i) (y i).1) ∧
    Num Γ (fun i => Roster.rank (c i (y i).1) (y i).2) :=
  Roster.decode m c (fun i => join (m i) (c i)) (fun _ => rfl) h.count h.widths y hy

end Letters

end Node

end GI.LogSquared.FrameRAM
end
