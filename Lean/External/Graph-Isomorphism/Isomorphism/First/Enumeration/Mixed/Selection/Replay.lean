module

public import Isomorphism.First.Enumeration.Mixed.Selection.Children
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Loop

@[expose] public section

/-!
# Bounded storage for one successive quotient action
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector

open Formula Image Mixed.Cover GI.Selection GI.Tables GI.Position.Equalizer
open GI.RAM.First.Quartic.LabelScheme GI.Faithful

open Replay

namespace World.Level

variable {u : World} (a : u.Level)

def code : Bits :=
  wrap ((Codec.permutation a.n).list.put (u.gens.map a.action.toPerm)) ++
    receipts ((List.ofFn (u.B.code ∘ a.names.cell)).map id)

def limit (n k : ℕ) :=
  Atom.Probe.space n k + 1 + Atom.Probe.space n k + Outer.space n n

private theorem size {X : Type} (l : List X) (f : X → Bits) (m : ℕ)
    (hf : ∀ x, (f x).length = m) :
    ((l.map f).flatMap wrap).length = (2*m+1)*l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append,ih,List.length_cons,
      Nat.mul_succ,wrap,Codec.nat_length,hf]
    omega

theorem capacity : a.code.length ≤ limit u.B.n u.gens.length := by
  have hp := Atom.Probe.list_size (u.gens.map a.action.toPerm) (List.length_map _).le
  have hx : Atom.Probe.space a.n u.gens.length ≤ Atom.Probe.space u.B.n u.gens.length := by
    unfold Atom.Probe.space
    have := a.bounded
    gcongr
  have hc : (receipts ((List.ofFn (u.B.code ∘ a.names.cell)).map id)).length ≤
      Outer.space u.B.n u.B.n := by
    rw [List.map_id,List.ofFn_eq_map,receipts,List.length_append,Codec.nat_length,
      List.length_map,size _ (u.B.code ∘ a.names.cell) u.B.n (fun i => u.B.length _),List.length_finRange]
    exact Nat.add_le_add (Nat.add_le_add_right a.bounded _)
      (Nat.mul_le_mul_left _ a.bounded)
  rw [code,List.length_append,wrap,List.length_append,Codec.nat_length]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (hp.trans hx) _)
    (hp.trans hx)) hc

theorem first (h : 2 ≤ a.n) : (a.names.parents (a.parent h)).flatMap u.scan =
    a.here.flatMap u.scan := by rw [here,dite_eq_left h]

theorem final (h : ¬2 ≤ a.n) : [] = a.here.flatMap u.scan := by
  rw [here,dite_eq_right h]
  rfl

end World.Level

variable {α : Type} {Γ : Context α} {u : α → World} {a : ∀ i, (u i).Level}

namespace View

theorem store (h : View Γ a) : Word Γ (fun i => (a i).code) :=
  (wrapping h.columns).append h.table

theorem load (h : Word Γ (fun i => (a i).code)) : View Γ a :=
  ⟨(suffix h).congr fun _ => rest_wrap _ _,(leading h).congr fun _ => part_wrap _ _⟩

variable (h : View Γ a) (d : Input Γ u)
include h d

theorem advance : View Γ (u := u) (fun i => (a i).advance) := by
  apply load
  apply cases_word (leBit (Num.const Γ 2) h.count)
  · apply ((h.reindex Subtype.val).next (fun z => z.property) (d.reindex Subtype.val)).store.congr
    intro z
    rw [World.Level.advance,dite_eq_left z.property]
  apply (h.reindex Subtype.val).store.congr
  intro z
  rw [World.Level.advance,dite_eq_right z.property]

theorem iterate {m : α → ℕ} (t : Num Γ m) :
    View Γ (u := u) (fun i => (World.Level.advance^[m i] (a i))) := by
  let v := fun i k => (World.Level.advance^[k] (a i)).code
  have cap := Atom.Probe.space_num d.degree d.generators
  have b := (((cap.add (Num.const _ 1)).add cap).add (Outer.space_num d.degree d.degree))
  apply load
  refine Outer.cycle v t b h.store (fun i k => World.Level.capacity _) ?_
  intro β Δ e r he k old
  let q := fun i => World.Level.advance^[k i] (a (e i))
  have w := load (Γ := Δ) (u := u ∘ e) (a := q) old
  exact (w.advance (d.pull e r he)).store.congr fun i => by
    simp only [q,v,Function.iterate_succ_apply']

theorem here : Cover.Roster Γ (fun i => (u i).B)
    (fun i => (a i).here.flatMap (u i).scan) := by
  let P := fun i => 2 ≤ (a i).n
  have yes : Cover.Roster (Γ.reindex (@Subtype.val α P)) (fun z => (u z.val).B)
      (fun z => (a z.val).here.flatMap (u z.val).scan) := by
    have q := (h.reindex (@Subtype.val α P)).candidates (fun z => z.property)
      (d.reindex Subtype.val)
    exact Archive.Visible.congr q fun z => (a z.val).first z.property
  have no : Cover.Roster (Γ.reindex (@Subtype.val α (fun i => ¬ P i))) (fun z => (u z.val).B)
      (fun z => (a z.val).here.flatMap (u z.val).scan) := by
    let e := @Subtype.val α (fun i => ¬ P i)
    exact Archive.Visible.congr (empty (Γ.reindex e) (fun z => (u (e z)).B))
      fun z => (a z.val).final z.property
  exact cases_word (leBit (Num.const Γ 2) h.count) yes no

theorem scan : Cover.Roster Γ (fun i => (u i).B)
    (fun i => (a i).sites.flatMap (u i).scan) := by
  let n := fun i => (u i).B.n
  let p := fun i (j : Fin (n i)) => (World.Level.advance^[j.val] (a i)).here.flatMap (u i).scan
  have b := (h.liftFin n).iterate (d.liftFin n) (Num.finIndex Γ n)
  exact Archive.Visible.congr (concat (A := fun i => (u i).B) p d.degree
    (b.here (d.liftFin n))) fun i => (a i).scan_eq.symm

end View

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector
