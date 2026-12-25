module

public import GIMachine.Graph.Recovery.Emit

@[expose] public section

/-!
# Building both marked graphs from the same original presentation
-/

namespace GI.RAM.Recovery
open Formula GI.Recovery GI.Recovery.Gadget

variable {α : Type} {Γ : Context α} {n : α → ℕ} {r : ∀ a, Rows (n a)}
    {i y : ∀ a, Fin (n a)}

def marks {k : ℕ} (swap : Bool) (x z : Fin k) : Fin (x.val+1) ↪ Fin k :=
  if swap then target x z else source x

theorem marks_num (swap : Bool)
    (hi : Num Γ (fun a => (i a).val)) (hy : Num Γ (fun a => (y a).val)) :
    Num (Γ.bindFin (fun a => (i a).val+1))
      (fun z => (marks swap (i z.1) (y z.1) z.2).val) := by
  let m := fun a => (i a).val+1
  have k := Num.finIndex Γ m
  cases swap with
  | false => exact k
  | true =>
    apply (k.iteEq (hi.liftFin m) (hy.liftFin m)
      (k.iteEq (hy.liftFin m) (hi.liftFin m) k)).congr
    intro z
    change _ = (Equiv.swap (i z.1) (y z.1) (source (i z.1) z.2)).val
    simp only [Equiv.swap_apply_def,Fin.ext_iff,apply_ite Fin.val]
    rfl

theorem order_num (hn : Num Γ n) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => order (n a) ((i a).val+1)) :=
  hn.add ((hn.mul (Num.const _ 2)).add ((hi.add (Num.const _ 1)).add (Num.const _ 1)))

theorem marked_rows (swap : Bool) (hn : Num Γ n)
    (hr : Word Γ (fun a => (Codec.rows _).put (r a)))
    (hi : Num Γ (fun a => (i a).val)) (hy : Num Γ (fun a => (y a).val)) :
    Word Γ (fun a => (Codec.rows _).put (rows (marks swap (i a) (y a)) (r a))) := by
  let N := fun a => order (n a) ((i a).val+1)
  let N' := fun z : Σ a, Fin (N a) => N z.1
  have hN := order_num hn hi
  apply emit_rows hN
  unfold rows
  apply emit_row (hN.liftFin N)
  let Δ := (Γ.bindFin N).bindFin N'
  apply adjacent_num (Γ := Δ) (n := fun z => n z.1.1) (m := fun z => (i z.1.1).val+1)
    (r := fun z => r z.1.1) (u := fun z => z.1.2) (v := fun z => z.2)
    (f := fun z => marks swap (i z.1.1) (y z.1.1)) ((hn.liftFin N).liftFin N') (((hi.add (Num.const _ 1)).liftFin N).liftFin N')
    ((hr.liftFin N).liftFin N')
  · exact marks_num (Γ := Δ) (n := fun z => n z.1.1) (i := fun z => i z.1.1) (y := fun z => y z.1.1) swap ((hi.liftFin N).liftFin N') ((hy.liftFin N).liftFin N')
  · exact (Num.finIndex Γ N).liftFin N'
  · exact Num.finIndex _ _

theorem query_word (hn : Num Γ n) (hr : Word Γ (fun a => (Codec.rows _).put (r a)))
    (hi : Num Γ (fun a => (i a).val)) (hy : Num Γ (fun a => (y a).val)) :
    Word Γ (fun a => query (r a) (i a) (y a)) :=
  (order_num hn hi).put.append ((marked_rows false hn hr hi hy).append
    (marked_rows true hn hr hi hy))

end GI.RAM.Recovery
