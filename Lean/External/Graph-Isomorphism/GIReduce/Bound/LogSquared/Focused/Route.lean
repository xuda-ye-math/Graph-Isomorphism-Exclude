module

public import GIReduce.Bound.LogSquared.Focused.Marked

@[expose] public section

/-!
# One frame and capacity for all radii

The two extra row actions remain in the local component of the
split. The order estimate on Q therefore holds at every radius.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Focused
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Linked
variable {G Q B : Type} [Group G] [Group Q] {s m n k a l W work calls fee : ℕ}
    {R : Numbered d s G} {t : Linked.Input d m s k n G Q}

open GI.Faithful.Linked.Input

structure Route (t : Linked.Input d m s k n G Q) (A : Parts t.S.rows (Fin l))
    (F : Frame j) (c : Rules) (w u N a W work calls : ℕ) where
  tables : TablesAt F c w u N work calls
  space : Capacity F c w u N a Q
  packets : W^42 ≤ N
  width : t.width^3 ≤ W
  parts : l+1 ≤ t.width^3
  pad : l*(k+1) ≤ W
  rows : t.MovingRows a
  link : Linkage (S := t.S) A t.source

namespace Route
variable {A : Parts t.S.rows (Fin l)}
    (D : Route t A F c w u N a W work calls) [DecidableEq G]
    (i : Fin k) (b : Fin n → Bool) (r : ℕ) (fee : ℕ)
    (f : Inputs F c w u)

variable (z : GeneratorCoset (t.S.isotropy i)) (h : t.screen A i r z = true)

omit [DecidableEq G] in
include D in
theorem bounded : GammaHat d t.S.points.toPerm.range :=
  GammaHat.of_surjective _ (MonoidHom.rangeRestrict_surjective _) D.rows.classBound

def mark := D.rows.marked A i r b z D.bounded D.link h

omit [DecidableEq G] in
include D h in
theorem stage : (t.stageProblem A i r b z D.bounded).width ≤ W :=
  (t.stage_width A i r b z D.bounded D.parts ((t.screen_iff A i r z).mp h).1).trans D.width

def run : Dialogue F c w u (Answer (t.groupAt i z)) :=
  Marked.solve D.tables D.space D.packets (D.mark i b r z h) (D.stage i b r z h) D.pad fee

theorem short : Tables.Compact m ((D.run i b r fee z h).run f) :=
  Marked.solve_short D.tables D.space D.packets (D.mark i b r z h) (D.stage i b r z h) D.pad fee f

theorem exact (hz : z.solutions = A.rooted t.S i r t.source b)
    (ok : Checks f (D.run i b r fee z h)) :
    values ((D.run i b r fee z h).run f) = (t.stageProblem A i r b z D.bounded).solutions :=
  Marked.solve_exact D.tables D.space D.packets (D.mark i b r z h) (D.stage i b r z h) D.pad fee f
    (D.link.independent (A.reached _ _ _ _ _ hz)) ok

theorem priced :
    let L := D.run i b r fee z h
    L.localCost f ≤ (W^2+1)*(fee+work) ∧ (L.requests f).length ≤ (W^2+1)*calls :=
  Marked.solve_priced D.tables D.space D.packets (D.mark i b r z h) (D.stage i b r z h) D.pad fee f

end Route
end GI.LogSquared.Wide.Focused
end
