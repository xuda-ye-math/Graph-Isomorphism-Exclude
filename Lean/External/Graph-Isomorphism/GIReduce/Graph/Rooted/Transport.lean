module

public import GIReduce.Graph.Rooted.Lift
public import GIReduce.Graph.Rooted.Coordinates

@[expose] public section

/-!
# Numerical formulas for lifted generators

A matrix lookup gives the origin and endpoint labels of a flag. Lifting
uses the old vertex image and the local rank of the endpoint. The second
part of the generator table consists of the padded local swaps.
-/

namespace GI.Graph.Rooted.Picture

def liftImage (p : Picture) (u : ℕ → ℕ) (i : ℕ) : ℕ :=
  let a := p.source i
  let b := p.oldDomain.select (u (p.oldDomain.rank a))
  let r := (p.fiber a).rank (p.target i)
  p.arcs.rank (cell p.order b ((p.fiber b).select r))

def swapImage (p : Picture) (s i : ℕ) : ℕ :=
  let x := row p.arcs.size s
  let y := col p.arcs.size s
  if p.source x = p.source y then
    (if i = x then y else if i = y then x else i)
  else i

def flagImage (p : Picture) (t : Table) (s : ℕ) : ℕ → ℕ :=
  if s < t.count then p.liftImage (t.image s) else p.swapImage (s-t.count)

def above (p : Picture) (t : Table) (s j : ℕ) : ℕ :=
  if j < p.oldDomain.size then (if s < t.count then t.image s j else j)
  else p.oldDomain.size + p.flagImage t s (j-p.oldDomain.size)

namespace Represents

variable {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V} {k : ℕ}
    {p : Picture} {label : V → ℕ} (h : p.Represents G R k label)

theorem liftImage (σ : stageGroup G R k) (u : ℕ → ℕ)
    (hu : ∀ a, u (h.old.index a).val = (h.old.index (σ.val a)).val)
    (f : Flag G R k) :
    p.liftImage u (h.arcs.index f).val = (h.arcs.index (flags _ (h.lift σ) f)).val := by
  let a := origin f
  let x : FlagsAt a := ⟨f,rfl⟩
  let y := h.matchFiber σ a x
  have src : p.oldDomain.select (u (p.oldDomain.rank (label a.val))) = label (σ.val a).val :=
    (congrArg p.oldDomain.select (hu a)).trans (h.old.select_index _)
  have dst : (p.fiber (label (σ.val a).val)).select
      ((p.fiber (label a.val)).rank (label (endpoint f).val)) = label (endpoint y.val).val := by
    have e := (h.fiber (σ.val a)).select_index y
    rw [show ((h.fiber (σ.val a)).index y).val = _ from h.match_rank σ a x] at e
    exact e
  unfold Picture.liftImage
  rw [h.source,h.target]
  dsimp only
  rw [src,dst,h.lift_flag σ a x,h.arcs.index_val,arcLabel,y.property]

theorem swapImage (f g z : Flag G R k) :
    p.swapImage (square h.arcs.index (f,g)).val (h.arcs.index z).val =
      (h.arcs.index (flags (stageGroup G R k) (twist _ (f,g)).val z)).val := by
  classical
  have e1 : label (origin f).val = label (origin g).val ↔ origin f = origin g :=
    (h.inj.comp Subtype.val_injective).eq_iff
  have e2 (x y : Flag G R k) :
      (h.arcs.index x).val = (h.arcs.index y).val ↔ x = y :=
    (Fin.val_injective.comp h.arcs.index.injective).eq_iff
  unfold Picture.swapImage
  rw [h.arcs.size_eq,square_val,row_cell (h.arcs.index f).isLt (h.arcs.index g).isLt,
    col_cell (h.arcs.index f).isLt (h.arcs.index g).isLt]
  dsimp only
  rw [h.source,h.source,twist_flags]
  by_cases ha : origin f = origin g
  · rw [ite_eq_left (e1.mpr ha),ite_eq_left ha,Equiv.swap_apply_def]
    simp only [e2,apply_ite (h.arcs.index),apply_ite Fin.val]
  · rw [ite_eq_right (e1.not.mpr ha),ite_eq_right ha]

variable {t : Table} {s : Generators (stageGroup G R k)}

theorem baseImage (ht : t.Tracks s.elems h.old.index (stageGroup G R k).subtype)
    (i : Fin (h.generators s).elems.length) (a : explored G R k) :
    (if i.val < t.count then t.image i.val (h.old.index a).val else (h.old.index a).val) =
      (h.old.index ((base _ ((h.generators s).elems.get i)).val a)).val := by
  have u : (Table.mk (localSwaps (stageGroup G R k) h.arcs.index).elems.length
      (fun _ j => j)).Tracks
      ((localSwaps (stageGroup G R k) h.arcs.index).elems.map (base _).ker.subtype)
      h.old.index (fun g => (base _ g).val) := by
    apply Table.Tracks.map
    refine ⟨rfl, fun j b => ?_⟩
    have eq := MonoidHom.mem_ker.mp
      ((localSwaps (stageGroup G R k) h.arcs.index).elems.get j).property
    change (h.old.index b).val =
      (h.old.index ((base _ ((localSwaps _ h.arcs.index).elems.get j).val).val b)).val
    rw [eq]
    rfl
  have v : t.Tracks (s.elems.map h.lift) h.old.index (fun g => (base _ g).val) :=
    Table.Tracks.map ht
  have e := (v.append u).move i a
  simp only [ite_apply] at e
  exact e

theorem flagImage (ht : t.Tracks s.elems h.old.index (stageGroup G R k).subtype)
    (i : Fin (h.generators s).elems.length) (f : Flag G R k) :
    p.flagImage t i.val (h.arcs.index f).val =
      (h.arcs.index (flags _ ((h.generators s).elems.get i) f)).val := by
  have v : (Table.mk t.count (fun j => p.liftImage (t.image j))).Tracks
      (s.elems.map h.lift) h.arcs.index (flags _) := by
    apply Table.Tracks.map
    exact ⟨ht.length,fun j => h.liftImage _ _ (ht.move j)⟩
  have u : (Table.mk (Nat.card (Flag G R k × Flag G R k)) p.swapImage).Tracks
      ((localSwaps (stageGroup G R k) h.arcs.index).elems.map (base _).ker.subtype)
      h.arcs.index (flags _) := by
    apply Table.Tracks.map
    apply Table.Tracks.map
    refine ⟨List.length_ofFn.symm,fun j z => ?_⟩
    let k' : Fin (Nat.card (Flag G R k × Flag G R k)) := ⟨j.val,by simpa using j.isLt⟩
    obtain ⟨⟨x,y⟩,e⟩ := (square h.arcs.index).surjective k'
    rw [List.get_eq_getElem,List.getElem_ofFn]
    change p.swapImage k'.val _ =
      (h.arcs.index (flags _ (twist _ ((square h.arcs.index).symm k')).val z)).val
    rw [← e, Equiv.symm_apply_apply]
    exact h.swapImage _ _ _
  exact (v.append u).move i f

theorem above (ht : t.Tracks s.elems h.old.index (stageGroup G R k).subtype)
    (i : Fin (h.generators s).elems.length) (x : explored G R k ⊕ Flag G R k) :
    p.above t i.val (join h.old.index h.arcs.index x).val =
      (join h.old.index h.arcs.index (liftRepresentation _ ((h.generators s).elems.get i) x)).val := by
  rcases x with a | f
  · rw [Picture.above,join_left,h.old.size_eq,ite_eq_left (h.old.index a).isLt]
    exact h.baseImage ht i a
  · rw [Picture.above,join_right,h.old.size_eq,ite_eq_right (not_lt.mpr (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left,h.flagImage ht]
    rfl

end Represents
end GI.Graph.Rooted.Picture
