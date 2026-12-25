module

public import GIE.Vectors.Read

@[expose] public section

/-! # Uniform cost for an arbitrary positive simple coprime query -/

noncomputable section
namespace GIE.Vectors.Simple

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.RAM.Quartic.Aligned.Common
open GI.LogSquared.Wide.Wire.LeafPlay Machine

variable (main : GI.CFSG) {l k : ℕ} (L : Backend.Leaves l Slots.exponent) (S : Backend.Tables l)

namespace Read

variable {α : Type} {Γ : Context α} {z : α → Simple} (h : Read Γ z)
  (i j : ∀ a, (z a).Row) (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val))

include h hi hj

theorem request : Word Γ (fun a => ((z a).ask main (i a) (j a)).input) := by
  have w := h.path
  have v := fun a => (z a).root.view
  have x := Affine.Induced.row h.data v w i hi _ h.source
  have y := Affine.Induced.row h.data v w j hj _ h.target
  have b := w.child.dimension.put.append w.child.write
  exact h.degree.put.append ((Fields.frame_word b).append
    ((Fields.frame_word x).append ((Fields.frame_word y).append (Word.const _ []))))

theorem receive
    (a : Word Γ (fun t => Solvable.reply ((z t).ask main (i t) (j t)).x.act
      (L.solve ((z t).ask main (i t) (j t))).data)) :
    Word Γ (fun t => Solvable.reply (z t).root.act
      (((z t).grid main L).get (i t) (j t))) :=
  Cells.shift_word (fun t => (z t).root.act) (fun t => (z t).root.last.embed)
    (fun t => (z t).root.last.rep (i t)) (fun t => (z t).root.last.rep (j t))
    (fun t => (L.solve ((z t).ask main (i t) (j t))).data) h.data.degree
    (Affine.Induced.rep h.data (fun t => (z t).root.view) h.path i hi)
    (Affine.Induced.rep h.data (fun t => (z t).root.view) h.path j hj) a

end Read

def query (u : Pairs atSize) := u.1.1.ask main u.1.2 u.2
def cellInput := indexed (indexed input atSize) (fun z => atSize z.1)

theorem one (h : k+1 ≤ l) :
    Routine k (fun z : Pairs atSize => z.1.1.root.d) cellInput
      (fun z => Solvable.reply z.1.1.root.act ((z.1.1.grid main L).get z.1.2 z.2)) := by
  have run : Routine l (fun u : Pair Slots.exponent => u.x.d) Pair.input
      (fun u => Solvable.reply u.x.act (L.solve u).data) := L.block
  refine (((run.pull (query main)).limit h).call cellInput
    (Transform.refl cellInput) ?_).post ?_
  · intro α Γ e a
    obtain ⟨hj,b⟩ := readNat a
    obtain ⟨hi,c⟩ := readNat b
    exact (read (z := fun i => (e i).1.1) c).request main
      (fun i => (e i).1.2) (fun i => (e i).2) hi hj
  · intro α Γ e a
    obtain ⟨u,r⟩ := readPair a
    obtain ⟨hj,b⟩ := readNat u
    obtain ⟨hi,c⟩ := readNat b
    exact (read (z := fun i => (e i).1.1) c).receive main L
      (fun i => (e i).1.2) (fun i => (e i).2) hi hj r

theorem routine (h : k+8 ≤ l) :
    Routine k (fun q => q.root.d) input
      (fun q => Solvable.reply q.root.act (q.solve main L S).answer) :=
  S.array group (grid main L) (by omega)
    (fun z hw => (read (z := z) hw).count)
    (fun z hw => (read (z := z) hw).header main L) (one main L h)

end GIE.Vectors.Simple
