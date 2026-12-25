module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Refine

@[expose] public section

/-!
# A single entry of the refinement rectangle

The first constraint is the inherited cell. The second is the
transporter computed from the two row labels. Their order matters
because conjunctions visit the suffix before the head.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

namespace Refining

open GI.RAM.First.Quartic.Restriction (request)
open GI.RAM.First.Listed.Merge (stream stream_eq)
open GI.RAM.First.Quartic.LabelCells (transport_word move_eq)

variable {p : Problem} (z : Refining p)

abbrev Entry := (z.I × p.H) × (z.J × p.H)

def ask (j : z.Entry) := pair (header p) (request p.base z.L z.B z.c z.e.lower j.1 j.2)

def parts (j : z.Entry) : List (Answer p.H) :=
  [z.c j.1.1 j.2.1, z.e.lower.move p.S (j.1.2 * z.L.label j.1.1) (j.2.2 * z.B.label j.2.1)]

abbrev command (j : z.Entry) := z.job j.1 j.2

section

variable {α : Type} {Γ : Context α} {v : α → Problem} (k : Access Γ v)
    (f : ∀ i, Refining (v i)) (j : ∀ i, (f i).Entry)

include k

theorem constraints (h : Word Γ (fun i => (f i).ask (j i))) :
    Word Γ (fun i => stream (v i).base ((f i).parts (j i))) := by
  obtain ⟨_,raw⟩ := readPair h
  unfold First.Quartic.Restriction.request at raw
  obtain ⟨hl,rest⟩ := readPair raw
  obtain ⟨hx,rest⟩ := readPair rest
  obtain ⟨hy,hc⟩ := readPair rest
  unfold First.Quartic.Restriction.perms at hl
  unfold First.Quartic.Restriction.fragment at hx hy
  have hm := transport_word k.size hl hx hy
  apply ((Num.const Γ 2).put.append (hc.append hm)).congr
  intro i
  rw [stream_eq,parts,List.flatMap_cons,List.flatMap_singleton]
  simp only [List.length_cons,List.length_nil]
  rw [← move_eq (v i).S (f i).e.lower]
  rfl

theorem cell (port : Live Γ v)
    (active : ∀ i q, q ∈ ((f i).command (j i)).requests (v i).x.f → (v i).active q)
    (h : Word Γ (fun i => (f i).ask (j i))) :
    Plays Γ (fun i => (v i).x.visible ((f i).command (j i)))
      (fun i => wire (v i) (((f i).command (j i)).run (v i).x.f)) :=
  k.impose port (fun i => (f i).parts (j i)) active (constraints k f j h)

end
end Refining

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

