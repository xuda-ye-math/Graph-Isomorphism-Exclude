module

public import GIReduce.Bound.Height.Joined.Quartic.Rate
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Branches

@[expose] public section

/-!
# The two late branches from the registered ordinary child ports

The plan provides one common amount for each entry frame. The same
procedure handles a direct entry and a temporary duplicated frame.
All ordinary calls are addressed as children of the current ticket.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tasks

universe n i

variable {d k e : ℕ} {hd : 5 ≤ d} {j u : Internal d} {R : Frame j} {F : Frame u}
    {t : Raised.Plan}

def comparison {D : Branch.{n,i,0}} {z : D.Node}
    (go : D.Calls (fun q : R.Request t.rules => q.val.Reply) z)
    (S : Core t hd k) (available : Raised.Late.Available t (lateTable t) j)
    (send : F.Sends D z t.a) :
    Supplier go S (lateTable t) F := by
  intro v H he entry scope w
  let s := H.lateStage he
  exact (s.solveExpanded go w S.order S.models S.estimates entry scope available.permit hd send
    S.tables S.correct S.priced (t.fee.eval (Scales.mk d).F v.measure)).price
      (comparison_work t S.order scope hd) (comparison_calls t S.order scope)

def supplier {X : Tariff.Auxiliary.{i}} (S : Core t hd k) (price : Mixed.Budget t e)
    (available : Raised.Late.Available t (lateTable t) j)
    (y : Mixed.Ticket R e) (go : Mixed.Respond R t e X (.inl y)) :
    Supplier go S (lateTable t) y.frame :=
  comparison go S available (Core.sends price y X)

/-- The stronger vector service can also use the same comparison. -/
def originalComparison {D : Branch.{n,i,0}} {z : D.Node}
    (go : D.Calls (fun q : R.Request t.rules => q.val.Reply) z)
    (S : t.Services hd k) (available : Raised.Late.Available t (lateTable t) j)
    (send : F.Sends D z t.a) :
    Raised.Late.Supplier go S (lateTable t) F :=
  comparison (hd := hd) go ⟨S.order,S.models,S.estimates,S.tables,S.correct,S.priced,S.affine,S.bounded⟩
    available send

end GI.Faithful.Ordinary.Frame.Quartic
