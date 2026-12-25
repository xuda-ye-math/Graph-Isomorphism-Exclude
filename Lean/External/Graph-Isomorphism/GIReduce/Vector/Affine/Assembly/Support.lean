module

public import GIReduce.Vector.Affine.Assembly.Routes
public import GIReduce.Table.One.Generators

@[expose] public section

/-!
# A single numbered permutation image for the local questions

The action consists of a permutation on the factor labels and one
local permutation per factor. The labels are at most as numerous as
the dimension, by independence and nonvanishing of the summands.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

open Equiv Tables.Label.Decode
variable {w} [DecidableEq P] {i : w.Index}

variable (w)

abbrev Row := Fin w.points.length

def index : w.Index ≃ w.Row where
  toFun j := ⟨_,List.idxOf_lt_length_of_mem (w.complete j)⟩
  invFun := w.points.get
  left_inv _ := List.idxOf_get _
  right_inv j := Fin.ext (List.get_idxOf w.nodup j)

theorem row_bound (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) :
    w.points.length ≤ N.dimension := by
  have hm := noFixed hs w.active
  have h (j : w.Index) := Submodule.exists_mem_ne_zero_of_ne_bot
    (w.system.nonzero hs x.cocycle hm hn j)
  choose b hb hb' using h
  have hi := (w.system.independent hm).linearIndependent _ hb hb'
  rw [N.dimension_eq,← Fintype.card_fin w.points.length,← Fintype.card_congr w.index]
  exact hi.fintype_card_le_finrank

def rowAction : RightAction N.G w.Row where
  act j g := w.index (w.labels.act (w.index.symm j) g)
  act_one j := by rw [w.labels.act_one,w.index.apply_symm_apply]
  act_mul j g h := by rw [w.labels.act_mul,w.index.symm_apply_apply]

theorem rowAction_eq (j : w.Row) (g : N.G) :
    w.index.symm (w.rowAction.act j g) = w.labels.act (w.index.symm j) g :=
  w.index.symm_apply_apply _

namespace Chart

variable {w} (C : w.Chart i)

abbrev Ambient := Wreath (Perm (Fin C.n)) w.Row

def induce : N.G →* C.Ambient where
  toFun g := ⟨fun j => C.map (w.route i (w.index.symm j) g),w.rowAction.toPerm g⟩
  map_one' := Wreath.ext (funext fun j => by simp [route_one]) (map_one _)
  map_mul' g h := by
    refine Wreath.ext (funext fun j => ?_) (map_mul _ _ _)
    change C.map (w.route i (w.index.symm j) (g*h)) =
      C.map (w.route i (w.index.symm j) g) *
        C.map (w.route i (w.index.symm ((w.rowAction.toPerm g)⁻¹ j)) h)
    rw [w.rowAction.inv_toPerm_apply,w.rowAction_eq,w.route_mul,map_mul]

def width := w.points.length + w.points.length * C.n

def encode : C.Ambient →* Perm (Fin C.width) :=
  Wreath.numbered w.points.length (MonoidHom.id _)

theorem injective : Function.Injective C.encode :=
  Wreath.numbered_injective _ _ Function.injective_id

def action : N.G →* Perm (Fin C.width) := C.encode.comp C.induce

end Chart
end GI.Vector.Affine.Job.Seed
