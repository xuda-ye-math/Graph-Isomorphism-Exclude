module

public import GITheory.Group.Linear.Orbit.Transitive

@[expose] public section

/-!
# Numbering the classes meeting a finite list

A class is coded by the sublist of listed points that belong to it.
Removing repeated sublists gives an explicit numbering and a choice
of representative for each class.
-/

namespace GI.Linear.Scan

variable {V : Type*}

structure Labels (S : Set V) where
  n : ℕ
  number : V → Fin n
  rep : Fin n → V
  mem : ∀ i, rep i ∈ S
  right : ∀ i, number (rep i) = i

variable [DecidableEq V] {S : Set V} (o : List V) (ho : ∀ y, y ∈ o ↔ y ∈ S)
    (h : S.Nonempty) (r : Setoid V) [DecidableRel r.r]

def numberClasses : {L : Labels S // ∀ x ∈ S, ∀ y ∈ S, L.number x = L.number y ↔ r x y} := by
  let key (x : V) := o.filter fun y => decide (r x y)
  let keys := (o.map key).dedup
  have hm (x : V) (hx : x ∈ S) : key x ∈ keys :=
    List.mem_dedup.mpr (List.mem_map_of_mem ((ho x).mpr hx))
  have hp : 0 < keys.length := by
    obtain ⟨x,hx⟩ := h
    exact List.length_pos_of_mem (hm x hx)
  let number (x : V) : Fin keys.length :=
    if he : key x ∈ keys then ⟨_,List.idxOf_lt_length_iff.mpr he⟩ else ⟨0,hp⟩
  have hn (x : V) (hx : x ∈ S) : keys.get (number x) = key x := by
    simp only [number,dite_eq_left (hm x hx)]
    exact List.getElem_idxOf _
  have hi (i : Fin keys.length) : (o.map key).idxOf (keys.get i) < (o.map key).length :=
    List.idxOf_lt_length_iff.mpr (List.mem_dedup.mp (List.get_mem keys i))
  let rep (i : Fin keys.length) := o[(o.map key).idxOf (keys.get i)]'(by
    simpa only [List.length_map] using hi i)
  have hr (i : Fin keys.length) : key (rep i) = keys.get i := by
    have he := List.getElem_idxOf (hi i)
    rw [List.getElem_map] at he
    exact he
  have hm' (i : Fin keys.length) : rep i ∈ S := (ho _).mp (List.getElem_mem _)
  have hd : keys.Nodup := List.nodup_dedup _
  have hright (i : Fin keys.length) : number (rep i) = i :=
    hd.get_inj_iff.mp ((hn _ (hm' i)).trans (hr i))
  refine ⟨⟨_,number,rep,hm',hright⟩,?_⟩
  intro x hx y hy
  change number x = number y ↔ r x y
  rw [← hd.get_inj_iff,hn x hx,hn y hy]
  constructor
  · intro he
    have hh : y ∈ key y := List.mem_filter.mpr ⟨(ho _).mpr hy,decide_eq_true (r.refl _)⟩
    rw [← he] at hh
    exact of_decide_eq_true (List.mem_filter.mp hh).2
  intro hxy
  apply List.filter_congr
  intro z _
  exact decide_eq_decide.mpr ⟨fun hxz => r.trans (r.symm hxy) hxz,r.trans hxy⟩

end GI.Linear.Scan
