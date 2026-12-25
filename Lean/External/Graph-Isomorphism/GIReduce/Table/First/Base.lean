module

public import GIReduce.Table.ViaTables
public import GIReduce.Graph.PayloadReply

@[expose] public section

/-!
# Reading a graph request as a table on the first domain

The subgroup lives in a product of two permutation groups. The first
coordinate already represents it faithfully on a valid graph request.
The second coordinate remains the row action. The valid request itself
supplies the columns, with their original order and multiplicities.
-/

namespace GI.Graph.Payload

open GI.Faithful GI.Tables

variable {d : ℕ} (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)

def firstBase : Numbered d w.p w.baseGroup where
  action := (MonoidHom.fst _ _).comp w.baseGroup.subtype
  injective := fun a b e => Subtype.ext (hf a.val a.property b.val b.property e)
  gens := inside w.baseGroup w.body.1 rfl
  generated := inside_generates _ _ rfl
  classBound := h

def firstTable : Tables.Input w.baseGroup :=
  Tables.string (w.firstBase h hf) w.rowAction w.body.2 w.body.2

theorem first_pair :
    (w.firstBase h hf).action.prod w.rowAction.toPerm = w.baseGroup.subtype := by
  have row : w.rowAction = RightAction.ofPerm ((MonoidHom.snd _ _).comp w.baseGroup.subtype) := rfl
  rw [row, RightAction.toPerm_ofPerm]
  rfl

theorem first_columns :
    ((w.firstTable h hf).packet (w.firstBase h hf)).body.1 = w.body.1 := by
  change (w.firstBase h hf).gens.map ((w.firstBase h hf).action.prod w.rowAction.toPerm) = _
  rw [w.first_pair h hf]
  exact inside_map w.baseGroup w.body.1 rfl

def firstMatrix : Tables.Matrix w.p w.x :=
  fun i j =>
    (Tables.stringEntry (w.firstBase h hf) w.rowAction w.body.2 w.body.2 i j).map
      (GeneratorCoset.project (w.firstBase h hf).action)

theorem first_packet :
    (w.firstTable h hf).packet (w.firstBase h hf) =
      ⟨w.p, w.x, w.body.1, w.firstMatrix h hf⟩ := by
  unfold Tables.Input.packet
  change Tables.Packet.mk w.p w.x
      ((w.firstBase h hf).gens.map ((w.firstBase h hf).action.prod w.rowAction.toPerm),
        w.firstMatrix h hf) = _
  rw [w.first_pair h hf]
  have hg : (w.firstBase h hf).gens.map w.baseGroup.subtype = w.body.1 :=
    inside_map w.baseGroup w.body.1 rfl
  exact congrArg (fun l => Tables.Packet.mk w.p w.x (l, w.firstMatrix h hf)) hg

theorem first_size :
    (w.firstTable h hf).measure (w.firstBase h hf) ≤ w.size ^ 14 := by
  have hw := w.size_inputs
  apply string_size _ _ _ _ w.min_size (by omega) (by omega)
  change (w.base h).gens.length ≤ w.size
  rw [base_length]
  omega

theorem first_correct {a : Tables.Answer w.baseGroup}
    (ha : (w.firstTable h hf).Good w.p a) :
    listGroup (w.ambient a) = w.answer ∧ (w.ambient a).length ≤ w.p * w.p := by
  rw [ambient, listGroup_map, List.length_map,
    string_generators (w.firstBase h hf) w.rowAction w.body.2 ha, w.solution_map]
  exact ⟨rfl, (Tables.generators_length ha).trans_eq (pow_two _)⟩

end GI.Graph.Payload
