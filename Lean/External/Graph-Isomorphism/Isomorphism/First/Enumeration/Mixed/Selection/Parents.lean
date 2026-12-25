module

public import Isomorphism.First.Enumeration.Mixed.Selection.Levels
public import Isomorphism.First.Caller.Layer.Chosen
public import GIMachine.First.Align.Service
public import GIMachine.First.Quartic.Radical.Parents
public import GIMachine.First.Quartic.LabelScheme.Domains

@[expose] public section

/-!
# Reading the least block map and its quotient action
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector

open Formula Image Mixed.Cover GI.Selection GI.Tables GI.Position.Equalizer
open GI.RAM.First.Quartic.LabelScheme GI.Faithful

open GI.Graph.FirstPlans.Frame.Layers (legend rowInput)
open GI.RAM.First.Quartic.Transitive (parent_perm)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {u : α → World}
    {a : ∀ i, (u i).Level}

structure View (Γ : Context α) {u : α → World} (a : ∀ i, (u i).Level) : Prop where
  table : Sheet Γ (fun i => (u i).B) (fun i => (a i).names.cell)
  columns : PermList Γ (fun i => (u i).gens.map (a i).action.toPerm)

namespace View

variable (h : View Γ a)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    View Δ (u := u ∘ e) (fun i => a (e i)) :=
  ⟨h.table.pull e k he,h.columns.pull e k he⟩

theorem reindex (e : β → α) : View (Γ.reindex e) (u := u ∘ e) (fun i => a (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (n : α → ℕ) : View (Γ.bindFin n) (u := u ∘ Sigma.fst) (fun z => a z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem count : Num Γ (fun i => (a i).n) := h.table.count

variable (s : ∀ i, 2 ≤ (a i).n)
include s

theorem labels : Word Γ (fun i => legend ((a i).parent (s i))) := by
  let L := First.Least.choice
  let cost := fun k t => L.A k * (16+t)^L.b
  have poly (k : ℕ) : Poly (cost k) :=
    (Poly.const (L.A k)).mul (Align.poly_pow ((Poly.const 16).add Poly.input) L.b)
  have v : Word Γ (fun i => rowInput (a i).action (u i).gens) := h.count.put.append h.columns
  apply Align.service L.program cost poly _ v
  intro k i t ht r lo hi
  apply (L.run k (a i).action (u i).gens (u i).generated (s i) r lo hi).mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [rowInput,Codec.list,List.length_append,Codec.nat_length,List.length_map] at ht
  omega

theorem size : Num Γ (fun i => (a i).m (s i)) :=
  (h.labels s).headField.congr fun _ => field_zero _ _

theorem parents : Parents Γ (fun i => ((a i).parent (s i)).parent) :=
  (Replay.payload (h.labels s)).congr fun _ => Replay.body_tag _ _

theorem upper : PermList Γ (fun i => (u i).gens.map ((a i).upper (s i)).toPerm) := by
  let l := fun i => (u i).gens
  let t := fun i => (l i).length
  have ht : Num Γ t := h.columns.count.congr fun _ => List.length_map _
  have p := Atom.Probe.entries (l := l) (f := fun i => (a i).action.toPerm) h.columns h.count
  have q := parent_perm (Γ := Γ.bindFin t) (fun z => (a z.1).parent (s z.1))
    (h.count.liftFin t) ((h.size s).liftFin t) ((h.parents s).liftFin t)
    (fun z => (l z.1).get z.2) p
  exact Atom.Probe.mapTables (l := l) (fun i => ((a i).upper (s i)).toPerm) ht q

end View

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector
