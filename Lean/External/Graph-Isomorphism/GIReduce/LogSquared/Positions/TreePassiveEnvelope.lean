module

public import GIReduce.LogSquared.Positions.TreePassiveExecution

@[expose] public section

/-!
# Parent domain bounds propagate through every recursive edge
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree Discrepancy

open GI.Service
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

variable (v : Instance p Y z)

structure Envelope (Y : Type) where
  size : ℕ
  points : ℕ
  image : Subgroup (Equiv.Perm Y)

variable (E : Envelope Y)

def Envelope.Allows :=
  v.d ≤ E.size ∧ v.P.degree Y ≤ E.points ∧ (perm v.q.incl).toPerm.range ≤ E.image

def Instance.envelope : Envelope Y :=
  ⟨v.d,v.P.degree Y,(perm v.q.incl).toPerm.range⟩

omit [DecidableEq Y] in
theorem Instance.start : v.envelope.Allows v := ⟨le_rfl,le_rfl,le_rfl⟩

theorem Setup.inside (D : Setup v) (hv : E.Allows v) (j : (D.front v).Job)
    (hd : (D.next v j).d ≤ v.d) : E.Allows (D.next v j) :=
  ⟨hd.trans hv.1,(D.points v j).trans hv.2.1,(D.subgroup v j).trans hv.2.2⟩

omit [DecidableEq Y] in
theorem Envelope.section_bound {a : ℕ} (h : Small a E.image) (hv : E.Allows v) :
    Small a (perm v.q.incl).toPerm.range := by
  let e := Subgroup.subgroupOfEquivOfLe hv.2.2
  exact h.section_of ⟨_,e.toMonoidHom,e.surjective⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

