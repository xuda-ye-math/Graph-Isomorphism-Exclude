module

public import GIMachine.Auxiliary.SingleExponential.Reply
public import GIReduce.Auxiliary.SingleExponential.Split
public import GIMachine.First.Listed.Merge.Word

@[expose] public section

/-!
# Reading, shifting and combining coded span replies

A failure occupies a record in the transversal stream. The merger reads
each flag and shifts the representative of each surviving coset on the
right. Compression and recomputation of the final unit are separate.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential

open Formula First First.Image GI.Faithful First.Quartic.Inflation
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra.Dispatch

namespace Job

variable (x : Job)

def numbered : Numbered x.n x.n x.G where
  action := x.u
  injective := x.faithful
  gens := x.q.gens
  generated := x.q.top
  classBound := GammaHat.of_injective x.u x.faithful (GammaHat.perm (by simp))

theorem first (r : Corrected x.q) :
    Listed.Merge.record x.n (x.encode r) = x.front r.forget :=
  Listed.Merge.record_eq x.numbered r.forget.answer (x.suffix r)

theorem combine (l : List (Option (GeneratorCoset x.G))) :
    Listed.Merge.raw x.n (Codec.nat.put l.length ++ l.flatMap (Solvable.reply x.u)) =
      Solvable.reply x.u (GeneratorCoset.merge l) := by
  have h := Listed.Merge.raw_eq x.numbered l
  rw [Listed.Merge.stream_eq] at h
  exact h

end Job

variable {α : Type} {Γ : Context α} {x : α → Job}

theorem forget_word (hn : Num Γ (fun i => (x i).n)) (r : ∀ i, Corrected (x i).q)
    (hr : Word Γ (fun i => (x i).encode (r i))) :
    Word Γ (fun i => (x i).front (r i).forget) :=
  (Listed.Merge.record_word hn hr).congr fun i => (x i).first (r i)

theorem suffix_word (hn : Num Γ (fun i => (x i).n)) (r : ∀ i, Corrected (x i).q)
    (hr : Word Γ (fun i => (x i).encode (r i))) :
    Word Γ (fun i => (x i).suffix (r i)) := by
  apply (hr.drop (forget_word hn r hr).length).congr
  intro i
  exact List.drop_left

namespace SplitRAM

variable {K Y : α → Type} [∀ i, Group (K i)]
    (s : ∀ i, Split (x i).q (K i) (Y i))
    (run : ∀ i g, ((s i).child g).Reply)
    (hn : Num Γ (fun i => (x i).n))
    (ht : PermList Γ (fun i => (s i).tails.map (x i).u))
    (hr : Word (Γ.bindFin fun i => (s i).tails.length) (fun z =>
      Solvable.reply ((x z.1).u.comp (s z.1).f) (run z.1 ((s z.1).tails.get z.2)).answer))

include hn ht hr

theorem combine :
    Word Γ (fun i => Solvable.reply (x i).u ((s i).combined (run i))) := by
  let l := fun i => (s i).tails
  let m := fun i => (l i).length
  let g := fun z : Σ i, Fin (m i) => (l z.1).get z.2
  have n := Atom.Probe.count (l := l) (f := fun i => (x i).u) ht
  have tables := Atom.Probe.entries (l := l) (f := fun i => (x i).u) ht hn
  have shifted := Solvable.shift (G := fun z : Σ i, Fin (m i) => (x z.1).G)
    (H := fun z => K z.1) (fun z => (x z.1).u) (fun z => (s z.1).f) g
    (fun z => (run z.1 (g z)).answer) (hn.liftFin m) tables hr
  have all := Restrict.flatMap_word (l := l)
    (f := fun i a => Solvable.reply (x i).u ((s i).placed (run i) a)) n shifted
  have stream : Word Γ (fun i => Codec.nat.put ((s i).responses (run i)).length ++
      ((s i).responses (run i)).flatMap (Solvable.reply (x i).u)) := by
    apply (n.put.append all).congr
    intro i
    simp only [Split.responses,l,List.length_map,List.flatMap_map]
  exact (Listed.Merge.raw_word hn stream).congr fun i => (x i).combine _

theorem merge :
    Word Γ (fun i => (x i).front ((s i).merge (run i))) :=
  ScanRAM.shorten (fun i => (x i).u) (fun i => (x i).faithful) hn
    (fun i => (x i).q.member) (fun i => (x i).q.member_spec)
    (fun i => (s i).combined (run i)) (combine s run hn ht hr)

theorem finish (test : Tests Γ x) : Word Γ (fun i => (x i).encode
    (corrected (x i).q (x i).e ((s i).merge (run i)))) :=
  recover_word test hn (fun i => (s i).merge (run i)) (merge s run hn ht hr)

end SplitRAM
end GI.RAM.Auxiliary.SingleExponential
