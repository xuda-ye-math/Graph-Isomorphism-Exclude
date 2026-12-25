module

public import GIMachine.First.Atom.Grow.Recover
public import GIMachine.First.Atom.Probe.Fix
public import GIMachine.First.Atom.Probe.Centralize

@[expose] public section

/-!
# The dense primitive branch of the atom routine

Read the stabilizer through its subtype embedding in the original degree.
Run the centralizer scan only on the optional outside generator. The
result feeds the exact normal subgroup recovery and final compression.
-/

noncomputable section

namespace GI.RAM.First.Atom.Grow

open Formula GI.Service Image

variable {α : Type} {Γ : Context α} (v : α → View)
    (s : ∀ a, List (v a).G) (x : ∀ a, (v a).X) {m : α → ℕ}
    (A : ∀ a, Piece ((v a).D.ρ.stabilizer (x a)) (m a))

theorem witness_word (hn : Num Γ (fun a => (v a).n))
    (hl : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (ha : PermList Γ (fun a => (A a).gens.map
      ((v a).act.comp ((v a).D.ρ.stabilizer (x a)).subtype))) :
    PermList Γ (fun a => witness (v a) (s a) (x a) (A a)) := by
  let E := fun a => (v a).restrict ((v a).D.ρ.stabilizer (x a))
  let J := fun a => (v a).D.grow (s a) (A a)
  let l := fun a => (v a).D.stab (J a) (x a)
  let o := fun a => ((E a).D.outside (l a) (A a).gens).toList
  let k := fun a => (o a).length
  have hstab : PermList Γ (fun a => (l a).map (E a).act) := by
    apply Word.congr (Probe.fix v J x hn (grow v s x A hn hl ha) hx)
    intro a
    exact congrArg (Codec.permutation (v a).n).list.put
      (stab_map (v a) (x a) (J a)).symm
  have ho := outside E l (fun a => (A a).gens) hn hstab ha
  have hc := Probe.centralize (fun z : Σ a, Fin (k a) => E z.1)
    (fun z => (A z.1).gens) (fun z => (o z.1).get z.2)
    (hn.liftFin k) (ha.liftFin k) (Probe.read E o hn ho)
  exact Probe.collect (l := o) (fun a g =>
    (((E a).D.centralize (A a).gens g).toList.map Prod.snd).map (E a).act)
    (Probe.length E o ho) hc

theorem densePiece [∀ a, Nontrivial (v a).G] (s : ∀ a, List (v a).G)
    (hs : ∀ a, listGroup (s a) = ⊤) (x : ∀ a, (v a).X) {m : α → ℕ}
    (A : ∀ a, Piece ((v a).D.ρ.stabilizer (x a)) (m a))
    (hp : ∀ a, (v a).D.ρ.Primitive) (hd : ∀ a, GI.Service.Dense (v a).D.ρ)
    (hn : Num Γ (fun a => (v a).n))
    (hl : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (ha : PermList Γ (fun a => (A a).gens.map
      ((v a).act.comp ((v a).D.ρ.stabilizer (x a)).subtype))) :
    PermList Γ (fun a => ((v a).D.densePiece (s a) (x a) (A a)
      (hs a) (hp a) (hd a)).gens.map (v a).act) :=
  Probe.short v (fun a => (v a).D.recover (s a) (x a) (A a)) hn
    (recover v s x A hn hl ha (witness_word v s x A hn hl hx ha))

end GI.RAM.First.Atom.Grow
