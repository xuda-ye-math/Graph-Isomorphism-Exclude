module

public import GIMachine.Quartic.Solvable.Family.Read
public import GIMachine.Quartic.Solvable.Selection.Pick

@[expose] public section

/-!
# First active block and passage to a quotient

The active test uses the rank of the actual rows, so a nonempty list
of zero vectors is skipped. The quotient operation projects all blocks
without discarding zero images or coalescing equal ones.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Family

open Formula Image GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {F : α → Frame} {k : α → ℕ}
    (h : Data Γ F) (B : ∀ a, (F a).N.Family (k a))
    (hb : Word Γ (fun a => packet (F a) (B a)))

include h hb

theorem active (i : ∀ a, Fin (B a).size) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => bit ((B a).active (i a) = true)) := by
  have r := Elimination.rank (p := fun a => (F a).p) (V := fun a => (F a).N.V)
    (fun a => (F a).N.coords.tests) (fun a => (B a).block (i a))
    h.prime h.width (read h B hb i hi)
  apply ((Num.const _ 0).iteLt r (Num.const _ 1) (Num.const _ 0)).congr
  intro a
  rw [GI.FiniteAlgebra.Dispatch.Frame.Family.active, decide_eq_true_eq]
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

theorem first (hn : ∀ a, k a < (F a).N.dimension) :
    Num Γ (fun a => ((B a).first (hn a)).val) := by
  let l := fun a => List.finRange (B a).size
  let m := fun a => (l a).length
  let i := fun z : Σ a, Fin (m a) => (l z.1).get z.2
  have hm : Num Γ m := (count B hb).congr fun _ => List.length_finRange.symm
  have hi : Num (Γ.bindFin m) (fun z => (i z).val) := by
    apply (Num.finIndex Γ m).congr
    intro z
    simp only [i, l, List.get_eq_getElem, List.getElem_finRange, Fin.val_cast]
  have ht := active (h.liftFin m) (fun z => B z.1) (hb.liftFin m) i hi
  have w := Selection.pick l (fun a => (B a).active) (fun _ j => Codec.nat.put j.val)
    hm ht hi.put (Num.const Γ 0).put
  apply w.headField.congr
  intro a
  have e : (l a).find? (B a).active = some ((B a).first (hn a)) :=
    (Option.some_get ((B a).active_some (hn a))).symm
  rw [e, Option.map_some, Option.getD_some]
  simpa using field_zero ((B a).first (hn a)).val []

theorem cut (hn : ∀ a, k a < (F a).N.dimension) :
    Word Γ (fun a => (F a).rows ((B a).cut (hn a)).rows) :=
  read h B hb (fun a => (B a).first (hn a)) (first h B hb hn)

theorem upper (C : ∀ a, (F a).N.Cut) (hc : Word Γ (fun a => (F a).rows (C a).rows)) :
    Word Γ (fun a => packet ((F a).upper (C a)) ((B a).upper (C a))) := by
  let m := fun a => (B a).size
  have hw := read (h.liftFin m) (fun z => B z.1) (hb.liftFin m) Sigma.snd (Num.finIndex Γ m)
  have hp := (h.liftFin m).project (fun z => C z.1) (hc.liftFin m)
    (fun z => (B z.1).block z.2) hw
  exact build (T := fun a => (F a).upper (C a)) (fun a => (B a).upper (C a))
    (count B hb) hp

end GI.RAM.First.Quartic.Inflation.Solvable.Family
