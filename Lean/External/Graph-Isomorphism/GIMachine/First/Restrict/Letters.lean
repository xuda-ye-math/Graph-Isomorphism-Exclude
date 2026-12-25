module

public import GIMachine.First.Restrict.Select
public import GIMachine.Graph.Rooted.Packet.Word
public import GIReduce.Table.Orbit.Restrict

@[expose] public section

/-!
# Applying both orientations of a letter

A right action is transmitted as a permutation homomorphism by applying
the inverse element. Thus the positive letters use a preimage search
and the inverse letters use a direct lookup.
-/

namespace GI.RAM.First.Restrict

open Formula Tables Graph.Rooted.Packet

def seek (n : ℕ) (f : ℕ → ℕ) (v : ℕ) := ∑ j ∈ Finset.range n, if f j = v then j else 0

theorem seek_unique {n : ℕ} (f : ℕ → ℕ) (v : ℕ) (i : Fin n)
    (h : ∀ j : Fin n, f j.val = v ↔ j = i) : seek n f v = i.val := by
  unfold seek
  rw [← Fin.sum_univ_eq_sum_range (fun j => if f j = v then j else 0),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i), ite_eq_left ((h i).mpr rfl)]
  exact fun j _ hj => ite_eq_right (mt (h j).mp hj)

def first (t : Tables.Packet) := readFirst t.degree t.rows (columns t)
def second (t : Tables.Packet) := readSecond t.degree t.rows (columns t)

def children (t : Tables.Packet) (v : ℕ) :=
  (List.range t.body.1.length).map (fun i => seek t.rows (second t i) v) ++
  (List.range t.body.1.length).map (fun i => second t i v)

theorem children_length (t : Tables.Packet) (v : ℕ) :
    (children t v).length = 2 * t.body.1.length := by simp [children, two_mul]

variable {G : Type} [Group G] {d p : ℕ} (R : Faithful.Numbered d p G) (t : Tables.Input G)

theorem first_eq (i : Fin R.gens.length) (j : Fin p) :
    first (t.packet R) i.val j.val = (R.action (R.gens.get i) j).val := by
  let ps := (t.packet R).body.1
  have h : ps.length = R.gens.length := by simp [ps, Input.packet]
  have e := readFirst_eq ps ⟨i.val,h.symm ▸ i.isLt⟩ j
  apply e.trans
  simp [ps, Input.packet, MonoidHom.prod_apply]
  rfl

theorem second_eq (i : Fin R.gens.length) (j : Fin t.rows) :
    second (t.packet R) i.val j.val = (t.action.toPerm (R.gens.get i) j).val := by
  let ps := (t.packet R).body.1
  have h : ps.length = R.gens.length := by simp [ps, Input.packet]
  have e := readSecond_eq ps ⟨i.val,h.symm ▸ i.isLt⟩ j
  apply e.trans
  simp [ps, Input.packet, MonoidHom.prod_apply]
  rfl

theorem positive_eq (i : Fin R.gens.length) (j : Fin t.rows) :
    seek t.rows (second (t.packet R) i.val) j.val = (t.action.act j (R.gens.get i)).val := by
  apply seek_unique
  intro u
  rw [second_eq, Fin.val_inj, ← t.action.inv_toPerm_apply]
  exact (Equiv.eq_symm_apply _).symm

theorem mapped_range {β : Type} (l : List β) (f : ℕ → ℕ) (g : β → ℕ)
    (h : ∀ i : Fin l.length, f i.val = g (l.get i)) :
    (List.range l.length).map f = l.map g := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [List.getElem_map, List.getElem_range, List.getElem_map]
  exact h ⟨i, by simpa only [List.length_map] using hi⟩

theorem children_eq (j : Fin t.rows) :
    children (t.packet R) j.val = (Sift.letters R.gens).map (fun g => (t.action.act j g).val) := by
  rw [children, show (t.packet R).body.1.length = R.gens.length by simp [Input.packet],
    Sift.letters, List.map_append, List.map_map]
  apply congrArg₂ List.append
  · exact mapped_range _ _ _ (fun i => positive_eq R t i j)
  · exact mapped_range _ _ _ (fun i => second_eq R t i j)

end GI.RAM.First.Restrict
