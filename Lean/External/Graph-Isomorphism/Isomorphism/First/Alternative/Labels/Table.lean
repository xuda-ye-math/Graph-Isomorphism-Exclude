module

public import Isomorphism.First.Alternative.Labels.Check
public import GIMachine.Graph.Rooted.Formula.Substitution

@[expose] public section

/-!
# A bounded table of binary relations

Rows follow the domain order. A unary field at offset i*n+j records
the entry at (i,j). All intermediate relations fit in 2*n*n bits.
-/

noncomputable section

namespace GI.RAM.FrameTable.Labels

open Formula

def row {n : ℕ} (p : Fin n → Prop) := fields (List.ofFn fun j => mark (p j))

def table {m n : ℕ} (r : Fin m → Fin n → Prop) :=
  (List.ofFn fun i => row (r i)).flatten

theorem row_read {n : ℕ} (p : Fin n → Prop) (j : Fin n) (tail : Bits) :
    field (row p ++ tail) j.val = mark (p j) := by
  obtain ⟨l,u,hl,he⟩ := fields_at (List.ofFn fun j => mark (p j)) j.val (by simp)
  rw [row,he,List.append_assoc,List.append_assoc,field_of_eq rfl hl,List.getElem_ofFn]

theorem table_read {m n : ℕ} (r : Fin m → Fin n → Prop) (i : Fin m) (j : Fin n) :
    field (table r) (i.val*n+j.val) = mark (r i j) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [table,List.ofFn_succ,List.flatten_cons]
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using row_read (r 0) j _
    rw [Fin.val_succ,Nat.succ_mul,add_comm (k.val*n),add_assoc]
    have he := field_skip (List.ofFn fun j => mark (r 0 j))
      (table (fun t : Fin m => r t.succ)) (k.val*n+j.val)
    rw [List.length_ofFn] at he
    exact he.trans (ih (fun t => r t.succ) k)

theorem row_length {n : ℕ} (p : Fin n → Prop) : (row p).length ≤ n*2 := by
  have h := Codec.nat.list_length_le (List.ofFn fun j => mark (p j)) 2 (by
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    rw [Codec.nat_length]
    exact Nat.add_le_add_right (mark_le _) _)
  rw [Codec.list,List.length_append,Codec.nat_length,List.length_ofFn] at h
  exact Nat.le_of_add_le_add_left h

theorem table_length {m n : ℕ} (r : Fin m → Fin n → Prop) : (table r).length ≤ m*(n*2) := by
  induction m with
  | zero => simp [table]
  | succ m ih =>
    rw [table,List.ofFn_succ,List.flatten_cons,List.length_append,Nat.succ_mul,add_comm (m*(n*2))]
    exact Nat.add_le_add (row_length _) (ih fun i => r i.succ)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {n : α → ℕ}
    {r : ∀ a, Fin (n a) → Fin (n a) → Prop}

def Grid (Γ : Context α) {n : α → ℕ} (r : ∀ a, Fin (n a) → Fin (n a) → Prop) :=
  Word Γ (fun a => table (r a))

theorem Grid.word (h : Grid Γ r) : Word Γ (fun a => table (r a)) := h

theorem Grid.weaken (h : Grid Γ r) {e : β → α} (i : Inclusion Γ Δ e) :
    Grid Δ (fun b => r (e b)) := h.word.weaken i

theorem Grid.liftFin (h : Grid Γ r) (m : α → ℕ) :
    Grid (Γ.bindFin m) (fun b => r b.1) := h.word.liftFin m

theorem Grid.congr {s : ∀ a, Fin (n a) → Fin (n a) → Prop} (h : Grid Γ r)
    (he : ∀ a i j, r a i j ↔ s a i j) : Grid Γ s :=
  (funext fun a => funext fun i => funext fun j => propext (he a i j) : r = s) ▸ h

theorem Grid.read (h : Grid Γ r) (hn : Num Γ n) {i j : ∀ a, Fin (n a)}
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Check Γ (fun a => r a (i a) (j a)) :=
  (h.word.field ((hi.mul hn).add hj)).congr fun _ => table_read _ _ _

theorem Grid.build (hn : Num Γ n)
    (h : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ i j : ∀ b, Fin (n (e b)), Num Δ (fun b => (i b).val) →
      Num Δ (fun b => (j b).val) → Check Δ (fun b => r (e b) (i b) (j b))) :
    Grid Γ r := by
  let n' : (Σ a, Fin (n a)) → ℕ := fun z => n z.1
  let Δ := (Γ.bindFin n).bindFin n'
  have hi := (Num.finIndex Γ n).liftFin n'
  have hj := Num.finIndex (Γ.bindFin n) n'
  have he := h (Δ := Δ) (fun z => z.1.1)
    ⟨fun k => some (some k),fun _ _ => rfl⟩ (fun z => z.1.2) (fun z => z.2) hi hj
  apply Word.tabulateFin hn (f := fun a i => row (r a i))
  apply (Word.tabulateFin (hn.liftFin n)
    (f := fun z j => Codec.nat.put (mark (r z.1 z.2 j))) he.num.put).congr
  intro z
  rw [row,fields,List.flatMap_def,List.map_ofFn]
  rfl

end GI.RAM.FrameTable.Labels
