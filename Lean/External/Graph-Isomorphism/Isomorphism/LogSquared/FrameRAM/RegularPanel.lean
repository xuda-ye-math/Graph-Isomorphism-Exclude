module

public import Isomorphism.LogSquared.FrameRAM.RegularRead

@[expose] public section

/-! # A physical chart on every panel with an ordered list of local groups -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
namespace Numbered
variable (b : Node) (u : RegularOrder b.v.P.T b.Y)

def node : Node :=
  { b with degree := u.degree, act := u.action.comp b.v.q.incl,
           faithful := u.faithful.comp b.v.q.injective }

def model : (node b u).Model := ⟨u.action,u.faithful,fun _ => rfl⟩

def ports : Ports (model b u) where
  atSite := ⟨fun z => u.slot (.inl z),fun _ _ e => Sum.inl.inj (u.slot.injective e)⟩
  move := u.move
  away := by
    intro y hy g h he
    obtain ⟨z,rfl⟩ := u.slot.surjective y
    rcases z with z|z
    · exact False.elim (hy ⟨z,rfl⟩)
    change Full b.v.P.T b.Y at g h
    change u.action g (u.slot (.inr z)) = u.action h (u.slot (.inr z))
    rw [u.passive,u.passive,he]

theorem owner (j : b.v.P.I) (y : Fin u.degree) :
    (ports b u).owns j y ↔
      ∃ x : Fin (u.labels j).rows.length,
        (u.slot (.inl ⟨j,(u.labels j).rows.get x⟩)).val = y.val := by
  constructor
  · rintro ⟨x,rfl⟩
    change b.v.P.T j at x
    exact ⟨Roster.position (u.labels j) x,by rw [Roster.retrieve];rfl⟩
  rintro ⟨x,e⟩
  exact ⟨_,Fin.ext e⟩

theorem fixed (g : b.H) (y : b.Y) :
    g ∈ (perm b.v.q.incl).stabilizer y ↔
      (node b u).act g (u.slot (.inr y)) = u.slot (.inr y) := by
  change ((b.v.q.incl g).2)⁻¹ y = y ↔
    u.action (b.v.q.incl g) (u.slot (.inr y)) = u.slot (.inr y)
  rw [u.passive,u.slot.injective.eq_iff,Sum.inr.injEq]
  exact (Equiv.symm_apply_eq (e := (b.v.q.incl g).2)).trans eq_comm

variable (p : α → Node) {d : ∀ i, RegularOrder (p i).v.P.T (p i).Y}

abbrev targets (d : ∀ i, RegularOrder (p i).v.P.T (p i).Y) :=
  fun i => node (p i) (d i)

theorem portTests (h : RegularOrder.Read Γ d) :
    Ports.Read Γ (p := fun i => model (p i) (d i))
      (fun i => ports (p i) (d i)) (fun i => (d i).sites.rows) := by
  refine ⟨h.degree,h.count,fun i => (d i).sites.all,fun i => (d i).sites.unique,?_⟩
  intro β Δ e inc j y hj hy
  let n := fun i => ((d (e i)).labels ((d (e i)).sites.rows.get (j i))).rows.length
  have r := (h.pull inc).labelSlot j hj
  apply (bit_exists (q := fun i x =>
    ((d (e i)).slot (.inl ⟨(d (e i)).sites.rows.get (j i),
      ((d (e i)).labels ((d (e i)).sites.rows.get (j i))).rows.get x⟩)).val = (y i).val)
    (h.size inc j hj) (bit_eq_num r (hy.liftFin n))).congr
  intro i
  exact congrArg bit (propext (owner (p (e i)) (d (e i)) _ _).symm)

theorem pointTests (h : RegularOrder.Read Γ d) :
    PointsRead Γ (fun i => node (p i) (d i)) (fun i => (d i).tail.rows) := by
  refine ⟨fun i => (d i).tail.all,h.back,?_⟩
  intro β Δ e inc j hj g hg
  let y := fun i => (d (e i)).tail.rows.get (j i)
  have k := (h.pull inc).tailSlot j hj
  have w := hg.apply (j := fun i => (d (e i)).slot (.inr (y i))) k
  apply (bit_eq_num w k).congr
  intro i
  exact congrArg bit (propext (Fin.val_inj.trans
    (fixed (p (e i)) (d (e i)) (g i) (y i)).symm))

end Numbered

end Node

end GI.LogSquared.FrameRAM
end
