module

public import GIMachine.Quartic.Affine.Height.Interface
public import GIMachine.First.Affine.Chart.Locate.Subgroup.Derived
public import GIMachine.First.Atom.Pointwise.Domain

@[expose] public section

/-!
# Passing ordered lists between residual domains

Restriction to a generated subgroup changes the element type and
keeps the same permutations in the ambient order. Inclusion of a
lower normal subgroup is handled before compression. This distinction
keeps the filtration and the final scheduled parts aligned.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Faithful GI.Height.Compute GI.Vector.Affine.Search
open GI.Service

section

variable (v : Atom.View) (K U : Subgroup v.G) (l : List v.G) (e : listGroup l = K)

theorem lift_eq : (fullList K l e).map (v.restrict K).act = l.map v.act := by
  change (liftList K l _).map (v.act ∘ K.subtype) = _
  rw [← List.map_map, liftList_map]

theorem inclusion_eq (hk : K ≤ U) :
    ((fullList K l e).map (Subgroup.inclusion hk)).map (v.restrict U).act = l.map v.act := by
  erw [List.map_map, ← lift_eq v K l e]
  rfl

theorem subtype_eq (z : List K) :
    (z.map K.subtype).map v.act = z.map (v.restrict K).act := by
  rw [List.map_map]
  rfl

end

variable {α : Type} {Γ : Context α} {v : α → Atom.View}
    {s : ∀ a, List (v a).G}

theorem lower (K U : ∀ a, Subgroup (v a).G) (e : ∀ a, listGroup (s a) = K a)
    (hk : ∀ a, K a ≤ U a) (h : Shown Γ v s) :
    Shown Γ (fun a => (v a).restrict (U a))
      (fun a => (fullList (K a) (s a) (e a)).map (Subgroup.inclusion (hk a))) :=
  Word.congr h fun a => congrArg (Codec.permutation _).list.put
    (inclusion_eq (v a) (K a) (U a) (s a) (e a) (hk a)).symm

theorem expand (K : ∀ a, Subgroup (v a).G) (e : ∀ a, listGroup (s a) = K a)
    (h : Shown Γ v s) :
    Shown Γ (fun a => (v a).restrict (K a)) (fun a => fullList (K a) (s a) (e a)) :=
  Word.congr h fun a => congrArg (Codec.permutation _).list.put
    (lift_eq (v a) (K a) (s a) (e a)).symm

theorem flatten (v : α → Atom.View) (K : ∀ a, Subgroup (v a).G)
    (z : ∀ a, List (K a)) (h : Shown Γ (fun a => (v a).restrict (K a)) z) :
    Shown Γ v (fun a => (z a).map (K a).subtype) :=
  Word.congr h fun a => congrArg (Codec.permutation _).list.put
    (subtype_eq (v a) (K a) (z a)).symm

theorem initialList (hn : Num Γ (fun a => (v a).n)) (h : Shown Γ v s)
    (B : ∀ a, NodeAt (v a)) (hb : Shown Γ v (fun a => (B a).gens)) :
    Shown Γ v (fun a => base (v a).D (s a) (B a) (some false)) := by
  have hd := First.Affine.Chart.Locate.Subgroup.derived_word v s (fun _ => 1) hn h (Num.const _ 1)
  apply Word.congr (hd.append hb)
  intro a
  exact congrArg (Codec.permutation _).list.put List.map_append.symm

theorem baseList (hn : Num Γ (fun a => (v a).n)) (h : Shown Γ v s)
    (B : ∀ a, NodeAt (v a)) (hb : Shown Γ v (fun a => (B a).gens)) (b : Option Bool) :
    Shown Γ v (fun a => base (v a).D (s a) (B a) b) := by
  cases b with
  | none => exact h
  | some _ => exact initialList hn h B hb

end GI.RAM.First.Quartic.Inflation.Affine.Height
