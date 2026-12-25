module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Wire

@[expose] public section

/-!
# Reading the paired factor tables

A single pass through the supplied ordered generators produces both the
restricted generators and the inverse images extended by the identity.
The tables have the same length even if the coordinate is trivial.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.DomainWire

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open TreeWire

variable {α : Type} {Γ : Context α} {q : α → Instance}
    {x : ∀ i, Frame history (q i)} {k : α → ℕ}
    (d : ∀ i, Display (x i) (Fin (k i))) (j : ∀ i, Fin (k i))
    (h : Cover.Shown Γ (fun i => board (q i)) (fun i => (d i).D.block (j i)))

include h

theorem forward (g : ∀ i, (x i).K) (hg : Scan.Table Γ (fun i => action (q i) (g i).val)) :
    Scan.Table Γ (fun i => ((d i).restrict (j i) (g i)).val) := by
  apply restrict q _ h (fun i => (q i).π (g i).val) hg
  intro i a
  obtain ⟨b,rfl⟩ := ((d i).e (j i)).surjective a
  change (((d i).e (j i)).symm _).val = (q i).π (g i).val
    (((d i).e (j i)).symm ((d i).e (j i) b)).val
  rw [(d i).on_domain,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem backward (g : ∀ i, (x i).K) (hg : Scan.Table Γ (fun i => action (q i) (g i).val)) :
    Scan.Table Γ (fun i => action (q i) ((d i).lift (j i) ((d i).restrict (j i) (g i))).val) :=
  mask q _ h (fun i => (q i).π (g i).val) hg
    (fun i => (q i).π ((d i).lift (j i) ((d i).restrict (j i) (g i))).val)
    (fun i _ => (d i).lift_in (j i) (g i)) (fun i _ => (d i).lift_out (j i) (g i))

theorem tables (hl : PermList Γ (fun i => (x i).l.map (action (q i)))) :
    PermList Γ (fun i => ((d i).generators (j i)).map Subtype.val) ∧
    PermList Γ (fun i => ((d i).generators (j i)).map
      (fun a => action (q i) ((d i).lift (j i) a).val)) := by
  let l := fun i => (x i).localList
  let n := fun i => (l i).length
  let f := fun i => ⇑((action (q i)).comp (x i).K.subtype)
  have hs : PermList Γ (fun i => (l i).map (f i)) := by
    apply Word.congr hl
    intro i
    dsimp only
    rw [← (x i).local_map,List.map_map]
    rfl
  have c := Atom.Probe.count (l := l) (f := f) hs
  have a := Atom.Probe.entries (l := l) (f := f) hs (Cover.Shown.size h)
  let r := fun z : Σ i, Fin (n i) => d z.1
  let t := fun z : Σ i, Fin (n i) => j z.1
  let g := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  constructor
  · apply Word.congr (Atom.Probe.mapTables (l := l)
      (fun i b => ((d i).restrict (j i) b).val) c (forward r t (h.liftFin n) g a))
    intro i
    dsimp only
    rw [Display.generators,List.map_map]
    rfl
  apply Word.congr (Atom.Probe.mapTables (l := l)
    (fun i b => action (q i) ((d i).lift (j i) ((d i).restrict (j i) b)).val) c
    (backward r t (h.liftFin n) g a))
  intro i
  dsimp only
  rw [Display.generators,List.map_map]
  rfl

end GI.RAM.Auxiliary.SingleExponential.Adaptive.DomainWire
