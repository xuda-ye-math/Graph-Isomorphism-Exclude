module

public import GIReduce.Bound.LogSquared.Equations.Cells
public import GIReduce.Table.StringSize

@[expose] public section

/-!
# Size and validation of the displacement table on arbitrary replies
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Tables
variable {p l s M : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {x : GI.Vector.Affine.Job N}
    {seed : x.Seed} (D : Affine.Rows seed l) (T : Numbered k s N.G)
    (L : Fin l → Fin l → N.Raw)

def matrix (i j : Fin l) := shrink T (aligned D L i j)

theorem matrix_eq : entries (matrix D T L) = entries (aligned D L) :=
  funext fun _ => funext fun _ => shrink_exact T _

def accepted := Linked.validate T D.action (matrix D T L)

theorem accepts (h : Accurate D L) : accepted D T L = true := by
  apply (Linked.validate_iff _ _ _).mpr
  rw [matrix_eq]
  exact compatible D L h

def table (ok : accepted D T L = true) : Tables.Input N.G where
  rows := l
  action := D.action
  cell := matrix D T L
  compatible := (Linked.validate_iff _ _ _).mp ok

theorem table_exact (ok : accepted D T L = true) (hs : N.action.Simple) (h : Accurate D L) :
    (table D T L ok).solutions = x.solutions := by
  change Matches D.action (entries (matrix D T L)) = _
  rw [matrix_eq,simultaneous D L hs h]

structure Room (s l M t : ℕ) : Prop where
  min : 16 ≤ M
  degree : s + 1 ≤ M
  rows : l + 1 ≤ M
  gens : t ≤ M

theorem table_size (ok : accepted D T L = true) (room : Room s l M T.gens.length) :
    (table D T L ok).measure T ≤ M ^ 14 := by
  apply Size.packet _ room.min room.degree room.rows
  · simpa only [Input.packet,List.length_map] using room.gens
  intro i j a ha
  change (matrix D T L i j).map (GeneratorCoset.project T.action) = some a at ha
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ha
  change (b.generators.map T.action).length ≤ _
  rw [List.length_map]
  exact (shrink_compact T _ b hb).trans (Size.up (by have := room.min; omega)
    (Nat.pow_le_pow_left (Nat.le_of_succ_le room.degree) _) (by decide))


end GI.LogSquared.Wide.Equations
end
