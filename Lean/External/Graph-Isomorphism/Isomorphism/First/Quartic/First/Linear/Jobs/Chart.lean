module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Response
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Layout

@[expose] public section

/-!
# A shared format for the two preliminary charts

Rows are indexed by their first occurrence in the stored list. The top
has its own degree and a numbered image on each generator. Each kernel
root retains its block position, so masking a block can be performed
without enumerating the possible subsets of rows.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs

open GI.Faithful GI.Abelian.Preliminary

variable {H Q I : Type} [Group H] [Group Q] [DecidableEq I] {n s : ℕ}
    (C : Cover.Chart H Q I n) (L : C.Layout) (B : List H) (top : Q →* Perm s)

def slot : Option I → ℕ
  | none => 0
  | some i => C.rows.idxOf i + 1

theorem slot_injective : Function.Injective (slot C) := by
  rintro (_|i) (_|j) h
  · rfl
  · cases h
  · cases h
  have he : C.rows.idxOf i = C.rows.idxOf j := Nat.succ.inj h
  have hi : (⟨_,List.idxOf_lt_length_of_mem (C.complete i)⟩ : Fin C.rows.length) =
      ⟨_,List.idxOf_lt_length_of_mem (C.complete j)⟩ := Fin.ext he
  simpa only [List.idxOf_get] using congrArg some (congrArg C.rows.get hi)

def chartRow (g : H) :=
  (C.view.ρ.toPerm g,top (C.top g),C.rows.map (fun i => slot C (L.slots g (some i))))

def chartBase (measure copies : ℕ) : Bits :=
  let row := (Codec.permutation n).pair ((Codec.permutation s).pair Codec.nat.list)
  Codec.nat.put measure ++ Codec.nat.list.put [n,s,copies] ++
  Codec.nat.list.put (C.rows.map fun i => slot C (some i)) ++
  Codec.nat.list.put (List.ofFn (fun y => slot C (L.owner y))) ++
  row.list.put (B.map (chartRow C L top)) ++
  (Codec.permutation n).list.put (C.roots.map C.view.ρ.toPerm) ++
  (Codec.permutation n).list.put (C.invisible.map C.view.ρ.toPerm)

def requestCodec (n : ℕ) := (Codec.permutation n).list.pair (Payload.cosetCodec n)

def chartWord (measure copies : ℕ) (r : Request H) : Bits :=
  chartBase C L B top measure copies ++
    (requestCodec n).put (r.first.map C.view.ρ.toPerm,r.second.project C.view.ρ.toPerm)

theorem chart_injective (measure copies : ℕ) :
    Function.Injective (chartWord C L B top measure copies) := by
  rintro ⟨x,⟨y,w⟩⟩ ⟨x',⟨y',w'⟩⟩ h
  unfold chartWord at h
  have e := (requestCodec n).injective (List.append_cancel_left h)
  have hm := List.map_injective_iff.mpr C.view.faithful
  have hx : x = x' := hm (congrArg Prod.fst e)
  have hy : y = y' := hm (congrArg GeneratorCoset.generators (congrArg Prod.snd e))
  have hw : w = w' := C.view.faithful (congrArg GeneratorCoset.rep (congrArg Prod.snd e))
  rw [hx,hy,hw]

def chartReply := response C.view.ρ.toPerm

omit [DecidableEq I] in
theorem chartReply_injective : Function.Injective (chartReply C) :=
  response_injective _ C.view.faithful

end GI.Quartic.Large.Linear.Jobs
