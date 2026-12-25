module

public import GIMachine.Quartic.Affine.Height.Track
public import GIMachine.Quartic.Affine.Height.Split
public import GIMachine.Quartic.Aligned.Common.Schedule.Iteration.Compute
public import GIReduce.Bound.Height.Local

@[expose] public section

/-!
# Ordered height witnesses and parts at an ordinary slot

The quotient map and its surjectivity justify the height computation.
Only permutations on the original points, the degree, and the two
generator lists are visible on the machine. The witness at height
zero is read from the initial column by truncated subtraction.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Faithful GI.Height.Compute GI.Vector.Affine.Search
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.Quartic.Aligned.Common.Schedule.Iteration

section

variable {d : ℕ} {j : Internal d} (F : Ordinary.Frame j)

def view : Atom.View where
  G := F.kernel
  X := Fin j.degree
  D := F.heightDomain
  n := j.degree
  e := Equiv.refl _
  order := by
    change (List.finRange j.degree).map id = _
    rw [List.map_id]

theorem applies (g : F.kernel) : (view F).act g = g.val.val := by
  change (Equiv.refl _).permCongrHom
    ((RightAction.ofPerm (j.cover.group.subtype.comp F.kernel.subtype)).toPerm g) = _
  rw [RightAction.toPerm_ofPerm]
  rfl

def query (a : Fin F.m) : Task where
  v := view F
  H := F.Part a
  π := F.localMap a
  onto := F.localOnto a
  s := F.roots
  hs := F.roots_generated
  k := F.localKernel a
  hk := F.localKernel_eq a

end

variable {α : Type} {Γ : Context α} {d : α → ℕ} {j : ∀ i, Internal (d i)}

abbrev Local (Γ : Context α) (F : ∀ i, Ordinary.Frame (j i)) (s : ∀ i, List (F i).kernel) :=
  PermList Γ (fun i => (s i).map (fun g => g.val.val))

theorem shown_iff (F : ∀ i, Ordinary.Frame (j i)) (s : ∀ i, List (F i).kernel) :
    Shown Γ (fun i => view (F i)) s ↔ Local Γ F s := by
  have e : (fun i => (s i).map (view (F i)).act) =
      (fun i => (s i).map (fun g => g.val.val)) := by
    funext i
    exact List.map_congr_left fun g _ => applies (F i) g
  unfold Shown Local
  rw [e]
  rfl

variable (o : Operations) (F : ∀ i, Ordinary.Frame (j i)) (a : ∀ i, Fin (F i).m)
    (hn : Num Γ (fun i => (j i).degree)) (hr : Local Γ F (fun i => (F i).roots))
    (hk : Local Γ F (fun i => (F i).localKernel (a i)))

include o hn hr hk

theorem filtration :
    Num Γ (fun i => ((F i).filtration (a i)).levels) ∧
    Word Γ (fun i => (query (F i) (a i)).columns ((F i).filtration (a i)).track) :=
  GI.RAM.Quartic.Aligned.Common.Schedule.Iteration.filtration (advances o)
    (fun i => query (F i) (a i)) hn ((shown_iff F _).mpr hr) ((shown_iff F _).mpr hk)

theorem witness : Local Γ F (fun i => ((F i).filtration (a i)).witness.gens) := by
  obtain ⟨hc, hw⟩ := filtration o F a hn hr hk
  apply (shown_iff F _).mp
  exact atColumn (fun i => query (F i) (a i)) (fun i => ((F i).filtration (a i)).levels)
    (fun i => ((F i).filtration (a i)).track) hw _ (hc.sub (Num.const _ 1))
    (fun _ => Nat.sub_le _ _)

theorem part (b : Option Bool) : Local Γ F (fun i => (F i).localPart (a i) b) := by
  have hw := witness o F a hn hr hk
  apply (shown_iff F _).mp
  exact splitList (fun i => query (F i) (a i)) hn ((shown_iff F _).mpr hk)
    ((shown_iff F _).mpr hw) o.enumerate o.rate b

end GI.RAM.First.Quartic.Inflation.Affine.Height
