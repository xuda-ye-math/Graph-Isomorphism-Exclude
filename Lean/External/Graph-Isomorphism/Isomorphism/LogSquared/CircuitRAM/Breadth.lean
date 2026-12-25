module

public import Isomorphism.LogSquared.CircuitRAM.History
public import GIMachine.First.Atom.Strong.Domain
public import GIMachine.First.Atom.Strip

@[expose] public section

/-! # A bounded event log for each breadth-first frontier -/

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

variable {α : Type} {Γ : Context α} (v : α → Atom.View) (s : ∀ a, List (v a).G)

open GI.RAM.First.Atom.Probe

/- The bound on a partial orbit is independent of the round counter.
This is the orbit iteration with the stopping time provided by the caller. -/
theorem stagesOf (r : α → ℕ) (hr : Num Γ r) {X : α → Type} [∀ a, DecidableEq (X a)] [∀ a, Fintype (X a)]
    (ρ : ∀ a, RightAction (v a).G (X a)) (x : ∀ a, X a)
    (k : ∀ a, (v a).G → ℕ)
    (he : ∀ a g h, k a g = k a h ↔ (ρ a).act (x a) g = (ρ a).act (x a) h)
    (hn : Num Γ (fun a => (v a).n)) (hb : Num Γ (fun a => Fintype.card (X a)))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hk : Computes Γ v k) :
    PermList Γ (fun a => (Sift.stages (ρ a) (x a) (s a) (r a)).map (v a).act) := by
  let l := fun a i => Sift.stages (ρ a) (x a) (s a) i
  let w := fun a i => (Codec.permutation (v a).n).list.put ((l a i).map (v a).act)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  refine Word.iterate (v := w) ?_ hr ?_ (space_num hn hb) ?_
  · apply Word.congr ((PermList.empty _).cons (Scan.Table.identity hn))
    intro a
    simp only [w, l, Sift.stages, List.map_cons, List.map_nil, map_one]
  · let u := fun z : α × ℕ => v z.1
    let m := fun z : α × ℕ => s z.1
    let t := fun z : α × ℕ => l z.1 z.2
    have old : PermList Δ (fun z => (t z).map (u z).act) := Word.input Δ none
    have hm : Num Δ (fun z => (u z).n) := hn.pull Prod.fst some (fun _ _ => rfl)
    have hgen : PermList Δ (fun z => (m z).map (u z).act) :=
      Word.pull hs Prod.fst some (fun _ _ => rfl)
    let full := fun z => Sift.expand (m z) (t z)
    have hf := expanded u m t hm hgen old
    let Θ := Δ.bindFin fun z => (full z).length
    have hkeys := hk Θ (fun z => z.1.1) (fun i => some (some i)) (fun _ _ => rfl)
      (fun z => (full z.1).get z.2) (read u full hm hf)
    apply Word.congr (prune u full (X := fun z => X z.1)
      (fun z => ρ z.1) (fun z => x z.1) (fun z => k z.1) (fun z => he z.1) hm hf hkeys)
    intro z
    simp only [w,l,full,t,u,m,Sift.stages]
  · intro a i _
    apply list_size
    rw [List.length_map]
    exact (Sift.reached_card (ρ a) (x a) (s a) i).symm.le.trans (Finset.card_le_univ _)

theorem breadth (x : ∀ a, (v a).X)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (k : α → ℕ) (hk : Num Γ k) :
    PermList Γ (fun a => (Sift.stages (v a).D.ρ (x a) (s a) (k a)).map (v a).act) := by
  refine stagesOf v s k hk (X := fun a => (v a).X) (fun a => (v a).D.ρ) x
    (fun a g => ((v a).e ((v a).D.ρ.act (x a) g)).val) ?_ hn
    (hn.congr fun a => (v a).size.symm) hs (label v x hn hx)
  intro a g h
  simp only [Fin.val_inj, Equiv.apply_eq_iff_eq]

end Wire

end GI.LogSquared.StraightLine
end
