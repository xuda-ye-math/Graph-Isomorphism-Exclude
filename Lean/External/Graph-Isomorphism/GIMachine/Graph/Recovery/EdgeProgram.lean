module

public import GIMachine.Graph.Recovery.Edges

@[expose] public section

/-!
# Compiling the endpoint tests to bit programs
-/

namespace GI.RAM.Recovery
open Formula First.Image First.Quartic.LabelScheme GI.Recovery GI.Recovery.Gadget Vertex

variable {α : Type} {Γ : Context α} {n m : α → ℕ} {r : ∀ a, Rows (n a)}
  {f : ∀ a, Fin (m a) ↪ Fin (n a)} {u v : ∀ a, Label (n a) (m a)}

theorem either {P Q : α → Prop} (hp : Num Γ (fun a => bit (P a)))
    (hq : Num Γ (fun a => bit (Q a))) : Num Γ (fun a => bit (P a ∨ Q a)) :=
  (bit_not (bit_and (bit_not hp) (bit_not hq))).congr (fun _ => by rw [← not_or,not_not])

theorem same {N : α → ℕ} {x y : ∀ a, Fin (N a)} (hx : Num Γ (fun a => (x a).val))
    (hy : Num Γ (fun a => (y a).val)) : Num Γ (fun a => bit (x a = y a)) :=
  (bit_eq_num hx hy).congr (fun _ => by rw [Fin.ext_iff])

theorem original_num (hn : Num Γ n) (hr : Word Γ (fun a => (Codec.rows _).put (r a)))
    (hu : Num Γ (fun a => (u a).val)) (hv : Num Γ (fun a => (v a).val)) :
    Num Γ (fun a => bit (OriginalEdge (r a) (u a) (v a))) := by
  unfold OriginalEdge
  apply bit_exists hn
  apply bit_exists (hn.liftFin n)
  let t := fun z : Σ a, Fin (n a) => n z.1
  apply bit_and
  · apply same ((hu.liftFin n).liftFin t)
    exact (Num.finIndex Γ n).liftFin t
  apply bit_and
  · apply same ((hv.liftFin n).liftFin t)
    exact Num.finIndex _ _
  · exact edge_num ((hr.liftFin n).liftFin t) ((Num.finIndex Γ n).liftFin t) (Num.finIndex _ _)

theorem forward_num (hn : Num Γ n) (hm : Num Γ m)
    (hf : Num (Γ.bindFin m) (fun z => (f z.1 z.2).val))
    (hu : Num Γ (fun a => (u a).val)) (hv : Num Γ (fun a => (v a).val)) :
    Num Γ (fun a => bit (Forward (f a) (u a) (v a))) := by
  unfold Forward Pendant Mark Step
  have pins (b : Bool) : Num (Γ.bindFin n)
      (fun z => (index (m := m z.1) (pin z.2 b)).val) := by
    simp only [index_pin]
    exact (hn.liftFin n).add (((Num.finIndex Γ n).mul (Num.const _ 2)).add (Num.const _ _))
  have start := (hn.add (hn.mul (Num.const Γ 2))).liftFin m
  have prev := start.add (Num.finIndex Γ m)
  have next := start.add ((Num.finIndex Γ m).add (Num.const _ 1))
  apply either
  · apply bit_exists hn
    apply bit_and
    · apply same (hu.liftFin n)
      exact Num.finIndex _ _
    · exact either (same (hv.liftFin n) (pins false)) (same (hv.liftFin n) (pins true))
  apply either
  · apply bit_exists hm
    apply bit_and
    · apply same (hu.liftFin m)
      exact hf
    · apply same (hv.liftFin m)
      simp only [index_path,Fin.val_succ]
      exact next.congr (fun _ => Nat.add_assoc ..)
  · apply bit_exists hm
    apply bit_and
    · apply same (hu.liftFin m)
      simp only [index_path,Fin.val_castSucc]
      exact prev.congr (fun _ => Nat.add_assoc ..)
    · apply same (hv.liftFin m)
      simp only [index_path,Fin.val_succ]
      exact next.congr (fun _ => Nat.add_assoc ..)

theorem adjacent_num (hn : Num Γ n) (hm : Num Γ m)
    (hr : Word Γ (fun a => (Codec.rows _).put (r a)))
    (hf : Num (Γ.bindFin m) (fun z => (f z.1 z.2).val))
    (hu : Num Γ (fun a => (u a).val)) (hv : Num Γ (fun a => (v a).val)) :
    Num Γ (fun a => bit (adjacent (f a) (r a) (index.symm (u a)) (index.symm (v a)) = true)) := by
  simp_rw [edges_iff]
  exact either (original_num hn hr hu hv)
    (either (forward_num hn hm hf hu hv) (forward_num hn hm hf hv hu))

end GI.RAM.Recovery
