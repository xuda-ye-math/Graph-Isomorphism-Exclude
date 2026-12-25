module

public import Isomorphism.LogSquared.CircuitRAM.Paths

@[expose] public section

/-! # Reading all orbit frontiers, candidate generators and trial residues -/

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
    (xs : ∀ a, List (v a).X)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val)))

include hn hs

theorem oneRow (x : ∀ a, (v a).X) (hp : Num Γ (fun a => ((v a).e (x a)).val)) :
    PermList Γ (fun a => (row (v a).D.ρ (x a) (s a)).map (v a).act) := by
  let n := fun a => Fintype.card (v a).X+1
  have k : Num Γ n := (hn.congr (fun a => (v a).size.symm)).add (Num.const _ 1)
  have first : PermList Γ (fun a => (Sift.letters (s a)).map (v a).act) := by
    apply Word.congr (hs.letters hn)
    intro a
    simp only [Sift.letters,List.map_append,List.map_map,Function.comp_def,map_inv]
  have second := times v (fun a => stages (v a).D.ρ (x a) (s a)) k
    (breadth (fun z : Σ a, Fin (n a) => v z.1) (fun z => s z.1)
      (fun z => x z.1) (hn.liftFin n) (hs.liftFin n) (hp.liftFin n) _ (Num.finIndex Γ n))
  have third := Probe.stabilizer v s x hn hs hp
  apply Word.congr ((first.append second).append third)
  intro a
  simp only [row,frontier,List.map_append,n]

include hx

theorem level (i : ∀ a, Fin (xs a).length) (hi : Num Γ (fun a => (i a).val)) :
    PermList Γ (fun a => (block (v a) (xs a) (s a) (i a)).map (v a).act) ∧
    PermList Γ (fun a => (tests (v a) (xs a) (s a) (i a)).map (v a).act) := by
  let p := fun a => (xs a).take (i a).val
  let x := fun a => (xs a).get (i a)
  let l := fun a => fixMany (v a).D.ρ (p a) (s a)
  let t := fun a => stabilizerList (v a).D.ρ (x a) (l a)
  let k := fun a => (t a).length
  let rest := fun a => (xs a).drop ((i a).val+1)
  let fix := fun a => Sift.fixing (v a).D.ρ (x a) (l a)
  have hl := Pointwise.fixMany v s p hn hs (Pointwise.take_word v xs _ hx hi)
  have hp := Pointwise.get_num v xs i hx hi
  refine ⟨oneRow v l hn hl x hp,?_⟩
  have tail := Pointwise.drop_word v xs _ hx (hi.add (Num.const _ 1))
  have hf := Pointwise.fixing v l x hn hl hp
  have ht := Probe.stabilizer v l x hn hl hp
  have e := Probe.entries (l := t) (f := fun a => (v a).act) ht hn
  have paths := emit (fun z : Σ a, Fin (k a) => v z.1) (fun z => fix z.1) (fun z => rest z.1)
    (hn.liftFin k) (hf.liftFin k) (tail.liftFin k) (fun z => (t z.1).get z.2) e
  apply Word.congr (Probe.collect (l := t)
    (fun a g => (walk (v a).D.ρ (rest a) (fix a) g).map (v a).act)
    (Probe.count (l := t) (f := fun a => (v a).act) ht) paths)
  intro a
  simp only [tests,List.map_flatMap,t,x,rest,fix,l,p]

end Wire

end GI.LogSquared.StraightLine
end
