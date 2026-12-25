module

public import Isomorphism.LogSquared.CircuitRAM.Search

@[expose] public section

/-! # Writing a gate by the least successful address in each search -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

def formatGate : Codec Instruction := Codec.nat.pair (Codec.nat.pair Codec.nat)

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Atom
open GI.Faithful (Perm)
namespace Wire

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {l : ∀ a, List (Perm (n a))} {x : ∀ a, Perm (n a)}
    (hn : Num Γ n) (hl : PermList Γ l) (hx : Scan.Table Γ x)

include hn hl hx

theorem instruction_word (e : ∀ a, Triple (l a) (x a)) :
    Word Γ (fun a => formatGate.put (instruction (l a) (x a) (e a))) := by
  let d := fun a => (l a).length
  let u := fun a => left (l a) (x a) (e a)
  let v := fun a => middle (l a) (x a) (e a)
  have h1 : Num Γ (fun a => (u a).val) :=
    least (fun a i => ∃ j k, matchesGate (l a) (x a) i j k) e hl.count
      (one (hn.liftFin d) (hl.liftFin d) (hx.liftFin d) Sigma.snd (Num.finIndex Γ d))
  have h2 : Num Γ (fun a => (v a).val) :=
    least (fun a j => ∃ k, matchesGate (l a) (x a) (u a) j k)
      (fun a => ⟨v a,right _ _ (e a),matches_output _ _ (e a)⟩) hl.count
      (two (hn.liftFin d) (hl.liftFin d) (hx.liftFin d) (fun z => u z.1) Sigma.snd
        (h1.liftFin d) (Num.finIndex Γ d))
  have h3 : Num Γ (fun a => (right (l a) (x a) (e a)).val) :=
    least (fun a k => matchesGate (l a) (x a) (u a) (v a) k)
      (fun a => ⟨_,matches_output _ _ (e a)⟩) hl.count
      (gate (hn.liftFin d) (hl.liftFin d) (hx.liftFin d)
        (fun z => u z.1) (fun z => v z.1) Sigma.snd
        (h1.liftFin d) (h2.liftFin d) (Num.finIndex Γ d))
  exact h1.put.append (h2.put.append h3.put)

end Wire

end GI.LogSquared.StraightLine
end
