module

public import GIMachine.Graph.Rooted.Packet.Read
public import GIMachine.Graph.Rooted.Formula.Tabulate

@[expose] public section

/-!
# The rectangular request is the numbered graph payload

Only values inside the transmitted rectangles matter. Equality is
proved on the entire bit string, preserving the order and multiplicity
of generators and the two different degrees of each record.
-/

namespace GI.Graph.Rooted.Packet

open GI.RAM GI.RAM.Formula

private theorem columns {α : Type} {n : ℕ} (f : ℕ → Bits)
    (v : Fin n → α) (c : α → Bits) (h : ∀ j : Fin n, f j.val = c (v j)) :
    (List.range n).flatMap f = (List.ofFn v).flatMap c := by
  rw [← flatMap_range, List.flatMap_def, List.map_ofFn]
  exact congrArg List.flatten (congrArg List.ofFn (funext h))

private theorem perm_eq {n : ℕ} (f : ℕ → ℕ) (σ : Equiv.Perm (Fin n))
    (h : ∀ j : Fin n, f j.val = (σ j).val) :
    Codec.nat.put n ++ (List.range n).flatMap (fun j => Codec.nat.put (f j + 1)) =
      (Codec.permutation n).put σ := by
  rw [permutation_put, entries]
  apply congrArg (List.append (Codec.nat.put n))
  apply columns
  intro j
  rw [h]
  rfl

private theorem colors_eq {n : ℕ} (f : ℕ → ℕ) (v : Fin n → ℕ)
    (h : ∀ j : Fin n, f j.val = v j) :
    Codec.nat.put n ++ (List.range n).flatMap (fun j => Codec.nat.put (f j)) =
      (Codec.nat.vector n).put v := by
  change _ = Codec.nat.put (List.ofFn v).length ++ (List.ofFn v).flatMap Codec.nat.put
  rw [List.length_ofFn]
  exact congrArg (List.append (Codec.nat.put n))
    (columns _ v Codec.nat.put (fun j => congrArg Codec.nat.put (h j)))

variable {a : Packet} {w : Payload}

private theorem rows_eq (h : a.Exact w) :
    (List.range w.body.1.length).flatMap (fun i =>
      Codec.nat.put w.p ++ (List.range w.p).flatMap (fun j => Codec.nat.put (a.first i j + 1)) ++
      Codec.nat.put w.x ++ (List.range w.x).flatMap (fun j => Codec.nat.put (a.second i j + 1))) =
      w.body.1.flatMap (Payload.pairCodec w.p w.x).put := by
  suffices ∀ f : ℕ → Bits, (∀ i : Fin w.body.1.length,
      f i.val = (Payload.pairCodec w.p w.x).put (w.body.1.get i)) →
      (List.range w.body.1.length).flatMap f = w.body.1.flatMap (Payload.pairCodec w.p w.x).put by
    apply this
    intro i
    rw [perm_eq _ _ (h.faithful i), List.append_assoc, perm_eq _ _ (h.action i)]
    rfl
  intro f hf
  have e := columns f w.body.1.get (Payload.pairCodec w.p w.x).put hf
  rwa [List.ofFn_get] at e

theorem Exact.encode_eq (h : a.Exact w) : a.encode = w.encode := by
  rw [encode, h.degree, h.positions, h.length, rows_eq h, List.append_assoc,
    colors_eq _ _ h.colors]
  change _ = Codec.nat.put w.p ++ (Codec.nat.put w.x ++
    ((Codec.nat.put w.body.1.length ++ w.body.1.flatMap (Payload.pairCodec w.p w.x).put) ++
      (Codec.nat.vector w.x).put w.body.2))
  simp only [List.append_assoc]

theorem Exact.decode (h : a.Exact w) : Payload.decode a.encode = some w := by
  rw [h.encode_eq, Payload.decode_encode]

end GI.Graph.Rooted.Packet
