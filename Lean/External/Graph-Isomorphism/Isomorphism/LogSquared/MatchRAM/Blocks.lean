module

public import Isomorphism.LogSquared.MatchRAM.Read

@[expose] public section

/-! # Enumerating words at a visible power of the alphabet size -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {a b : α → Deck} {x y : ∀ i, (a i).G} {l : ∀ i, List (a i).G}

open GI.LogSquared.Classical.Twist.Data (tuples tuples_size)
variable {m : α → ℕ}

def Blocks (Γ : Formula.Context α) (a : α → Deck) (s : ∀ i, List (List (a i).G)) :=
  Archive.Visible Γ (fun i => (a i).block) s

theorem block (w : Ready Γ a) (h : Items Γ a l) (hm : Num Γ m)
    (hc : Num Γ (fun i => (l i).length ^ m i)) (pos : ∀ i, 0 < (l i).length) :
    Blocks Γ a (fun i => lists (l i) (m i)) := by
  let r := fun i => tuples (l i) (m i)
  let n := fun i => (r i).length
  let k := fun z : Σ i, Fin (n i) => m z.1
  have v := h.visible w
  have t := tuple_entry ((v.liftFin n).liftFin k) ((hm.liftFin n).liftFin k)
    ((hc.liftFin n).liftFin k) (fun z => pos z.1.1) (fun z => z.1.2)
    ((Num.finIndex Γ n).liftFin k) Sigma.snd (Num.finIndex _ k)
  have len : Num Γ n := hc.congr fun _ => (tuples_size ..).symm
  apply Archive.map r (fun _ => List.ofFn) len
  let q := fun z : Σ i, Fin (n i) => List.ofFn ((r z.1).get z.2)
  have mq : Num (Γ.bindFin n) (fun z => (q z).length) :=
    (hm.liftFin n).congr fun _ => List.length_ofFn.symm
  apply Atom.Probe.mapTables (l := q) (n := fun z => (a z.1).n)
    (fun z => (a z.1).act) mq
  let e := fun z : Σ i, Fin (q i).length =>
    (⟨z.1,z.2.cast List.length_ofFn⟩ : Σ i, Fin (k i))
  apply (t.pull (Δ := (Γ.bindFin n).bindFin fun z => (q z).length) e id
    (by rintro (_|_) _ <;> rfl)).congr
  intro i
  simp only [e,Deck.mark,q,List.get_eq_getElem,List.getElem_ofFn]
  rfl

end GI.LogSquared.Wide.Wire.MatchPlay
end
