module

public import GIMachine.Quartic.Affine.Advance.Map
public import GIMachine.Quartic.Affine.Advance.Code
public import GIMachine.First.Atom.Pointwise.Domain

@[expose] public section

/-!
# Ordered kernel generators and projections of a compressed sublist
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

open Nonprincipal

section

variable {α : Type} {Γ : Context α} {n : α → ℕ} (v : α → Atom.View)
    (l : ∀ i, List (v i).G) (f : ∀ i, (v i).G → Perm (n i))

theorem memberRow (hm : Num Γ (fun i => (v i).n)) (hn : Num Γ n)
    (hs : PermList Γ (fun i => (l i).map (v i).act))
    (ht : PermList Γ (fun i => (l i).map (f i)))
    (g : ∀ i, (v i).G) (hg : Scan.Table Γ (fun i => (v i).act (g i)))
    (inside : ∀ i, g i ∈ l i) : Scan.Table Γ (fun i => f i (g i)) := by
  let k := fun i => (l i).length
  let q := fun i y => decide (y = g i)
  have matchBit : Num (Γ.bindFin k) (fun z => bit (q z.1 ((l z.1).get z.2) = true)) := by
    have dist := (Atom.Probe.read v l hm hs).distance_num (hg.liftFin k) (hm.liftFin k)
    apply (bit_isZero dist).congr
    intro z
    rw [Scan.distance_eq, (v z.1).faithful.eq_iff]
    exact congrArg bit (propext ⟨fun he => decide_eq_true he,fun he => of_decide_eq_true he⟩)
  have hit (i : α) : (l i).find? (q i) = some (g i) := by
    cases e : (l i).find? (q i) with
    | none => exact (List.find?_eq_none.mp e _ (inside i) (decide_eq_true rfl)).elim
    | some y => exact congrArg some (of_decide_eq_true (List.find?_some (p := q i) e))
  obtain ⟨i,hi,eq⟩ := find_some (l := l) (q := q) (Atom.Probe.length v l hs) matchBit hit
  exact Word.congr (Atom.Probe.get (l := l) (f := f) ht hn (i := i) hi) fun a =>
    congrArg (fun x => (Codec.permutation (n a)).put (f a x)) (eq a)

set_option maxHeartbeats 450000 in
theorem compressedRows (hm : Num Γ (fun i => (v i).n)) (hn : Num Γ n)
    (hs : PermList Γ (fun i => (l i).map (v i).act))
    (ht : PermList Γ (fun i => (l i).map (f i))) :
    PermList Γ (fun i => ((v i).D.reduce (l i)).map (f i)) := by
  let r := fun i => (v i).D.reduce (l i)
  let k := fun i => (r i).length
  have hr := Atom.Pointwise.reduced v l hm hs
  refine Atom.Probe.mapTables (l := r) f (Atom.Probe.length v r hr) ?_
  exact memberRow (Γ := Γ.bindFin k) (n := fun z => n z.1) (fun z => v z.1) (fun z => l z.1) (fun z => f z.1)
    (hm.liftFin k) (hn.liftFin k) (hs.liftFin k) (ht.liftFin k)
    (fun z => (r z.1).get z.2) (Atom.Probe.read v r hm hr)
    (fun z => (compressWith_sublist (v z.1).D.member (l z.1)).subset (List.get_mem (r z.1) z.2))

end

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {K : ∀ a, (M a).NormalNode} {a R : α → ℕ}

theorem nextRows (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
    (K : ∀ i, (M i).NormalNode) (A : ∀ i, (M i).Advance (K i) (a i) (R i))
    (hk : PermList Γ (fun i => (K i).gens.map (u i)))
    (hn : Num Γ (fun i => (A i).quotient.size))
    (hf : PermList Γ (fun i => (M i).gens.map (A i).quotient.map)) :
    PermList Γ (fun i => (A i).next.gens.map (u i)) := by
  let n := fun i => (K i).gens.length
  let f := fun i => (A i).quotient.map
  let t := fun i => view (v i)
  have hm : PermList Γ (fun i => (K i).gens.map (t i).act) := by
    apply Word.congr hk
    intro i
    simp only [t,view_act]
  have hx : PermList Γ (fun i => (K i).gens.map (f i)) := by
    refine Atom.Probe.mapTables (l := fun i => (K i).gens) (fun i => f i)
      (Atom.Probe.length t _ hm) ?_
    exact mapAt (h.liftFin n) (fun z => v z.1) (fun z => f z.1)
      (hn.liftFin n) (hf.liftFin n) (fun z => (K z.1).gens.get z.2)
      (Atom.Probe.entries (l := fun i => (K i).gens) (f := fun i => u i) hk h.degree)
  have hz := Atom.Pointwise.kernelList t (fun i => (K i).gens)
    (fun i => RightAction.ofPerm (f i)) (fun _ => Equiv.refl _)
    (fun i => List.finRange (A i).quotient.size) (fun _ => List.map_id _)
    h.degree hm hn (by
      apply Word.congr hx
      intro i
      dsimp only
      rw [RightAction.toPerm_ofPerm]
      rfl)
  let s := fun i => (M i).π.kernelList (RightAction.ofPerm (f i))
    (M i).points (List.finRange _) (K i).gens
  have hd : PermList Γ (fun i => (s i).map (searchView (v i)).act) := hz
  apply Word.congr (Atom.Pointwise.reduced (fun i => searchView (v i)) s h.degree hd)
  intro i
  dsimp only
  rw [search_act]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Principal
