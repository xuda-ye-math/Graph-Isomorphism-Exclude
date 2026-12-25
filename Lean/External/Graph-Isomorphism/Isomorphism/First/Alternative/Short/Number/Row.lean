module

public import Isomorphism.First.Alternative.Short.Read.Interface
public import Isomorphism.First.Alternative.Short.Number.Sum
public import GIMachine.First.Wreath.Ambient

@[expose] public section

/-!
# From wreath rows to numbered permutations

The local table at a destination block is read in the order prescribed
by the ambient wreath action. The emitted permutation has the block
points first, including when the local domain is empty.
-/

namespace GI.RAM.ShortRead

open Formula First GI.Faithful

def bases {s q : ℕ} (r : Faithful.Row s q) :=
  (Codec.permutation s).list.put (List.ofFn r.1)

theorem read_base {s q : ℕ} (r : Faithful.Row s q) (i : Fin q) (j : Fin s) :
    Meet.image (s+1) (bases r) i.val j.val - 1 = (r.1 i j).val := by
  let l := List.ofFn r.1
  let t : Fin l.length := ⟨i.val,by simp [l]⟩
  have h := Meet.image_eq (s+1) (Codec.permutation s).put id
    (fun σ rest y => Meet.value_at σ y rest) Meet.skip_perm l l.length [] t j
  rw [List.append_nil] at h
  have e : l.get t = r.1 i := by simp [l,t]
  rw [e] at h
  exact (congrArg (fun x => x-1) h).trans (Nat.add_sub_cancel _ 1)

variable {α : Type} {Γ : Context α} {s q : α → ℕ}

theorem Row.bases_word {r : ∀ a, Faithful.Row (s a) (q a)}
    (h : Row Γ r) (hq : Num Γ q) : Word Γ (fun a => bases (r a)) := by
  have data := Word.tabulateFin hq (f := fun a i => (Codec.permutation (s a)).put ((r a).1 i))
    h.base
  refine (hq.put.append data).congr ?_
  intro a
  change _ = Codec.nat.put (List.ofFn (r a).1).length ++
    (List.ofFn (r a).1).flatMap (Codec.permutation (s a)).put
  rw [List.length_ofFn,List.flatMap_def,List.map_ofFn]
  rfl

theorem row_table {d : α → ℕ} {G : α → Type} [∀ a, Group (G a)]
    (R : ∀ a, Numbered (d a) (s a) (G a)) (z : ∀ a, Wreath (G a) (Fin (q a)))
    (hs : Num Γ s) (hq : Num Γ q)
    (h : Row Γ (fun a => (fun i => (R a).action ((z a).base i),(z a).outer))) :
    Scan.Table Γ (fun a => Blocks.number (R a) (q a) (z a)) := by
  let row := fun a => (fun i => (R a).action ((z a).base i),(z a).outer)
  have ho := (Word.field (Word.lift h.outer) ((Num.index Γ).add (Num.const _ 1))).sub
    (Num.const _ 1)
  have hb := (Meet.image_num (hs.add (Num.const _ 1)).lift.lift
    (h.bases_word hq).lift.lift ho.lift (Num.index Γ.bind)).sub (Num.const _ 1)
  have he := Blocks.emit_word (o := fun a => Scan.value (z a).outer)
    (b := fun a i j => Meet.image (s a+1) (bases (row a)) i j - 1) hs hq ho hb
  exact he.congr fun a => Blocks.emit_eq _ _ _ _ (Scan.value_eq _) (read_base (row a))

end GI.RAM.ShortRead
