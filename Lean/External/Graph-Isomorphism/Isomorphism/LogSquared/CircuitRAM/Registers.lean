module

public import Isomorphism.LogSquared.CircuitRAM.Code
public import Isomorphism.LogSquared.CircuitRAM.Writer

@[expose] public section

/-! # Charging the register prefixes and all operand indices -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Atom
open GI.Faithful (Perm)
namespace Wire

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {l : ∀ a, List (Perm (n a))} {x : ∀ a, Perm (n a)}
    (hn : Num Γ n) (hl : PermList Γ l) (hx : Scan.Table Γ x)

variable {s t : ∀ a, List (Perm (n a))} (hs : PermList Γ s) (ht : PermList Γ t)
include hn

include hl in
theorem take {k : α → ℕ} (hk : Num Γ k) (h : ∀ a, k a ≤ (l a).length) :
    PermList Γ (fun a => (l a).take (k a)) := by
  let j := fun a (i : Fin (k a)) => i.castLE (h a)
  have g := (hl.liftFin k).get (hn.liftFin k) (i := fun z => j z.1 z.2) (Num.finIndex Γ k)
  apply Word.congr (tables (fun a i => (l a).get (j a i)) hk g)
  intro a
  apply congrArg (Codec.permutation (n a)).list.put
  apply List.ext_getElem
  · simp [h a]
  · intro i hi hi'
    simp [j]

include hs ht

theorem prior (i : ∀ a, Fin (t a).length) (hi : Num Γ (fun a => (i a).val)) :
    PermList Γ (fun a => earlier (s a) (t a) (i a)) :=
  (hs.cons (Scan.Table.identity hn)).append
    (take hn ht hi (fun a => (i a).isLt.le))

theorem program_word (h : ∀ a, Trace (stock {1} (s a)) (t a)) :
    Word Γ (fun a => formatGate.list.put (compile (s a) (t a) (h a))) := by
  let k := fun a => (t a).length
  have p := prior (hn.liftFin k) (hs.liftFin k) (ht.liftFin k) Sigma.snd (Num.finIndex Γ k)
  have addr := instruction_word (hn.liftFin k) p (ht.entries hn)
    (fun z => names (s z.1) (t z.1) (h z.1) z.2)
  have all := Word.tabulateFin ht.count
    (f := fun a i => formatGate.put (op (s a) (t a) (h a) i)) addr
  apply (ht.count.put.append all).congr
  intro a
  simp only [compile,Codec.list,List.length_ofFn,List.flatMap_def,List.map_ofFn]
  rfl

end Wire

end GI.LogSquared.StraightLine
end
