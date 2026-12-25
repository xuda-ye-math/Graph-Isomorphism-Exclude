module

public import GIMachine.First.Atom.Pointwise.Fast
public import GIMachine.First.Atom.Pointwise.Roster
public import GIMachine.First.Atom.Pointwise.Columns
public import GIMachine.First.Atom.Rename.Quotient

@[expose] public section

/-!
# Kernel generators and pointwise stabilizers for the atom search

The auxiliary table need not be faithful. Its points come first in the
stabilizer base, followed by the faithful domain. Projection back to the
faithful table precedes the final generator compression.
-/

namespace GI.RAM.First.Atom.Pointwise

open Formula Image GI.Service

variable {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)

theorem reduced (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act)) :
    PermList Γ (fun a => ((v a).D.reduce (s a)).map (v a).act) :=
  Word.congr (hs.compressed hn) (fun a =>
    congrArg (Codec.permutation _).list.put ((v a).reduce (s a)).symm)

theorem kernelList {Y : α → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
    (σ : ∀ a, RightAction (v a).G (Y a)) {m : α → ℕ}
    (e : ∀ a, Y a ≃ Fin (m a)) (ys : ∀ a, List (Y a))
    (hy : ∀ a, (ys a).map (e a) = List.finRange (m a))
    (hn : Num Γ (fun a => (v a).n)) (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hm : Num Γ m)
    (ht : PermList Γ (fun a => (s a).map
      ((e a).permCongrHom.toMonoidHom.comp (σ a).toPerm))) :
    PermList Γ (fun a => ((v a).D.ρ.kernelList (σ a) (v a).D.points (ys a) (s a)).map
      (v a).act) := by
  let w := fun a => joined (v a) (σ a) (e a)
  let u := fun a => ⇑(v a).act
  let z := fun a => ⇑(w a).act
  let t := fun a => ⇑((e a).permCongrHom.toMonoidHom.comp (σ a).toPerm)
  have hz := join_list (m := m) s u z t hn hm hs ht (fun a => left_action (v a) (σ a) (e a))
    (fun a => right_action (v a) (σ a) (e a))
  have h := fastPointwise w s (fun a => (ys a).map Sum.inr)
    (fun a => (v a).D.points.map Sum.inl) (hn.add hm) hz (other_points v σ e ys hy hn hm)
    (original_points v σ e hn)
  exact left_list (m := m)
    (fun a => (v a).D.ρ.kernelList (σ a) (v a).D.points (ys a) (s a))
    u z hn hm h (fun a => left_action (v a) (σ a) (e a))

theorem kernel (P : ∀ a, Partition (v a).D)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hm : Num Γ (fun a => Fintype.card (Quotient (P a).r)))
    (hp : Word Γ (fun a => fields ((v a).D.points.map fun x =>
      (P a).points.idxOf (Quotient.mk _ x)))) :
    PermList Γ (fun a => ((P a).kernel (s a)).map (v a).act) := by
  apply reduced v (fun a =>
    (v a).D.ρ.kernelList (P a).action (v a).D.points (P a).points (s a)) hn
  exact kernelList v s (fun a => (P a).action) (fun a => Rename.blockNumber (P a))
    (fun a => (P a).points)
    (fun a => View.number_order (P a).points (List.nodup_dedup _) (P a).covers) hn hs hm
    (Rename.blocks v s P hn hs hm hp)

theorem fixedPart (p : ∀ a, (v a).X → Prop) [∀ a, DecidablePred (p a)]
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hp : Word Γ (fun a => fields ((v a).D.points.map fun x => GI.Graph.bit (p a x)))) :
    PermList Γ (fun a => ((v a).D.fixedPart (s a) (p a)).map (v a).act) := by
  let l := fun a => (v a).D.points.filter fun x => decide (p a x)
  exact reduced v (fun a => (v a).D.pointwise (l a) (s a)) hn
    (fastPointwise v s l (fun a => (v a).D.points) hn hs (marked v p hn hp) (all_points v hn))

end GI.RAM.First.Atom.Pointwise
