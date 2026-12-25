module

public import GIE.Anchors.Digits
public import GIE.Arrays.Choose

@[expose] public section

/-! # Testing spanning and merging full cosets on the work tape -/

noncomputable section
namespace GIE.Anchors.Pair

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GI.FiniteAlgebra.Transport
open GIE.Arrays GIE.Machine GIE.Wire GIE.Lift GIE.Closure GIE.Boundary

variable {α : Type} {Γ : Context α} {f : α → Pair} {S : CoprimeSolver}
open scoped Classical

def input (u : Pair) :=
  Codec.nat.put u.width ++ (Codec.nat.put u.n ++ (Codec.nat.put u.t ++
    (Codec.nat.put u.k ++ pair (board u.G.Adj) (board u.H.Adj))))

structure Visible (Γ : Context α) (f : α → Pair) : Prop where
  size : Num Γ (fun i => (f i).n)
  threshold : Num Γ (fun i => (f i).t)
  length : Num Γ (fun i => (f i).k)
  width : Num Γ (fun i => (f i).width)
  left : Board Γ (fun i => (f i).G.Adj)
  right : Board Γ (fun i => (f i).H.Adj)

theorem read (x : Word Γ (fun i => (f i).input)) : Visible Γ f := by
  obtain ⟨a,x⟩ := readNat x
  obtain ⟨b,x⟩ := readNat x
  obtain ⟨c,x⟩ := readNat x
  obtain ⟨d,x⟩ := readNat x
  obtain ⟨e,g⟩ := readPair x
  exact ⟨b,c,d,a,e,g⟩

theorem Visible.write (x : Visible Γ f) : Word Γ (fun i => (f i).input) :=
  x.width.put.append (x.size.put.append (x.threshold.put.append
    (x.length.put.append (writePair x.left x.right))))

theorem Visible.source_num (h : Visible Γ f) :
    Num Γ (fun i => (f i).source.val) := by
  let r i := (f i).width
  let n (z : Pos r) := (f z.1).n
  have v := paint_visible (n := n) (k := fun z => (f z.1).k)
    (G := fun z => (f z.1).G) (a := Sigma.snd) (h.size.liftFin r)
    (h.length.liftFin r) (h.width.liftFin r) (h.left.lift r) (Num.finIndex Γ r)
  have m := compute (h.size.liftFin r) (h.threshold.liftFin r) v.color v.arc v.seed
  have p : Truth (Γ.bindFin r) (fun z => (f z.1).spans z.2) :=
    Truth.all (F := fun z : Pos r => (paint (f z.1).G z.2).domain (f z.1).t) (h.size.liftFin r)
      ((m.lift n).get (x := Sigma.snd) (Num.finIndex (Γ.bindFin r) n))
  have a := Truth.any (F := fun i => (f i).spans) h.width p
  exact Machine.first_num (fun i => (f i).possible) h.width ((a.lift r).imp p)

def ask (z : Positions count) := z.1.task z.2

theorem send : Transform (Machine.indexed input count) (fun z => (ask z).input) := by
  intro α Γ g w
  obtain ⟨e,h⟩ := readNat w
  let f (i) := (g i).1
  have a := read (f := f) h
  apply Expansion.Visible.write (u := fun i => ask (g i))
  exact ⟨a.size,a.threshold,
    paint_visible (G := fun i => (f i).H) (a := fun i => (g i).2)
      a.size a.length a.width a.right e,
    paint_visible (G := fun i => (f i).G) (a := fun i => (f i).source)
      a.size a.length a.width a.left a.source_num,
    unit_word _ a.size⟩

theorem filter_word (S : CoprimeSolver) :
    Transform (fun z => pair (ask z).input (Candidate.word ((ask z).output S)))
      (fun z => Candidate.record (z.1.trial S z.2)) := by
  intro α Γ g w
  obtain ⟨x,v⟩ := readPair w
  let f i := ask (g i)
  have a := Expansion.visible (u := f) x
  have b := compute a.size a.degree a.right.color a.right.arc a.right.seed
  let n i := (f i).n
  have c : Truth Γ (fun i => (g i).1.usable (g i).2) :=
    Truth.all (F := fun i => (f i).right) a.size
      ((b.lift n).get (x := Sigma.snd) (Num.finIndex Γ n))
  apply (c.word v (Word.bit _ false)).congr
  intro i
  dsimp only
  by_cases e : (g i).1.usable (g i).2
  · rw [trial,ite_eq_left e,ite_eq_left e]; rfl
  · rw [trial,ite_eq_right e,ite_eq_right e]; rfl

theorem run (h : SubsetProgram 20 S) (k : ℕ) :
    Routine k Pair.t input (fun u => Candidate.record (u.answer S)) := by
  have a : Routine 16 (fun z : Positions count => z.1.t) (Machine.indexed input count)
      (fun z => Candidate.record (z.1.trial S z.2)) := (((expansion_service h).pull ask).call (fun z => (ask z).input) send send).post
    (filter_word S)
  have m : Count input count := fun f w => (read (f := f) w).width
  have r := Routine.view (k := k+1) (d := Pair.t)
    (f := fun u i => Candidate.record (u.trial S i)) m a
  apply (r.call input (fun _ w => w) (fun _ w => w)).post
  intro α Γ f w
  obtain ⟨b,c⟩ := readPair w
  exact unite_word (a := fun i => (f i).trial S) (read (f := f) b).size (m f b) c

end GIE.Anchors.Pair
