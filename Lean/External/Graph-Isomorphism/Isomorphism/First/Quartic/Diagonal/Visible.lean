module

public import Isomorphism.First.Quartic.Diagonal.Pair
public import Isomorphism.First.Quartic.Diagonal.Local
public import Isomorphism.First.Quartic.Diagonal.Numbered

@[expose] public section

/-!
# Building and restoring the diagonal child

Both operations use the original short request and the visible top
reply. No correctness hypothesis is needed to evaluate either formula.
-/

namespace GI.RAM.ShortRead.Diagonal

open Formula First GI.Faithful First.Image

variable {α : Type} {Γ : Context α} {d : α → ℕ}
    {r : ∀ a, Short (d a)} {z : ∀ a, GeneratorCoset (r a).Top}

theorem child (hr : Word Γ (fun a => (r a).encode))
    (hz : Word Γ (fun a => (r a).topWire (z a))) :
    Word Γ (fun a => ((r a).diagonalInput (r a).computed (z a)).payload.encode) := by
  obtain ⟨t,l⟩ := parseShort (r := r) hr
  have h := shape (r := r) t l
  have g := local_list h l
  have p := product (fun a => (r a).onLocal) h.localDegree
    (fun a => (r a).localGens) (fun a => (r a).localGens) g g
  let u := fun a => (r a).second.prodMap (r a).second
  let s := fun a => (r a).paired (r a).computed (z a)
  have q := (paired (r := r) (z := z) hr hz).2.congr fun a =>
    compose (r a).square.action (u a) (s a)
  exact request (d := d) (m := fun a => (r a).squareDegree)
    (G := fun a => (r a).Local × (r a).Local)
    (fun a => (r a).square) (fun a => (s a).project (u a))
    (fun a => Paired.diagonalCoset (r a).localGens)
    (h.localDegree.add h.localDegree) p q (local_diagonal h g)

theorem restored {v : ∀ a, ((r a).diagonalInput (r a).computed (z a)).Reply}
    (hr : Word Γ (fun a => (r a).encode))
    (hz : Word Γ (fun a => (r a).topWire (z a)))
    (hv : Word Γ (fun a => ((r a).diagonalInput (r a).computed (z a)).encodeReply (v a))) :
    Word Γ (fun a => (r a).wireReply ((r a).restore (r a).computed (z a) (v a))) := by
  obtain ⟨t,l⟩ := parseShort (r := r) hr
  obtain ⟨hp,hq⟩ := paired (r := r) (z := z) hr hz
  exact Pullback.restored (r := r) (z := z) (v := v) (shape (r := r) t l) hp hq hv

end GI.RAM.ShortRead.Diagonal
