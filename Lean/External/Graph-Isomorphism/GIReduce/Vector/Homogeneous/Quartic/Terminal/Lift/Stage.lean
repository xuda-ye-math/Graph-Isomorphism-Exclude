module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Lift.Price
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Compose

@[expose] public section

/-!
# Installing subgroup table matching on the root cover

The quotient map and its kernel enter the proof of validity. The
machine data for changing groups consist of the embedding and the
two numbered presentations. Only the ambient bit allowance is needed
from the calling stage because every auxiliary degree is zero.
-/

namespace GI.Vector.Homogeneous.Terminal.Lift

open GI.Faithful GI.Tables GI.Bound GI.Quartic

variable {p d n n' : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N M : GI.Vector.Affine.Frame.{0,0} p P d} {L : Type} [Group L]
    {μ : N.G →* L} {r r' : Rates} {t : Tables.Input M.G}
    (S : Subframe N μ M)

def stageRaw (hn : N.Bounds n) (m : Monomial) (hs : n' ≤ m.eval (Scales.mk d).P n)
    (q : Match r d n' (Relative.presentation M) (μ.comp S.into) t)
    (hb : (bits r m).eval (Scales.mk d).P n ≤ r'.localPrice.bits.eval (Scales.mk d).P n) :
    Stage d n r' (Relative.presentation N) μ (t.Good (Fintype.card P))
      (rawWork r m d n) ((calls r m).eval (Scales.mk d).P n) where
  body := transport (Relative.presentation M) (Relative.presentation N) S.into q.body r' n
  valid := correct _ _ _ q.body q.single μ S.inj S.full q.valid
  priced f := by
    have h := transport_priced (Relative.presentation M) (Relative.presentation N) S.into q.body
      q.priced ((by decide : 2 ≤ 16).trans hn.large) hn.gens m hs f
    exact ⟨h.1, h.2.1, fun w hw => (h.2.2 w hw).trans hb⟩

def stage (hd : 5 ≤ d) (hn : N.Bounds n) (m : Monomial) (hs : n' ≤ m.eval (Scales.mk d).P n)
    (q : Match r d n' (Relative.presentation M) (μ.comp S.into) t)
    (hb : (bits r m).eval (Scales.mk d).P n ≤ r'.localPrice.bits.eval (Scales.mk d).P n) :
    Stage d n r' (Relative.presentation N) μ (t.Good (Fintype.card P))
      ((work r m).eval (workScale d) n) ((calls r m).eval (Scales.mk d).P n) :=
  (stageRaw S hn m hs q hb).widen (work_bound r m hd ((by decide : 2 ≤ 16).trans hn.large)) le_rfl

theorem stage_single (hd : 5 ≤ d) (hn : N.Bounds n) (m : Monomial)
    (hs : n' ≤ m.eval (Scales.mk d).P n)
    (q : Match r d n' (Relative.presentation M) (μ.comp S.into) t)
    (hb : (bits r m).eval (Scales.mk d).P n ≤ r'.localPrice.bits.eval (Scales.mk d).P n) :
    Singles (stage S hd hn m hs q hb).body :=
  pairs (Relative.presentation M) (Relative.presentation N) S.into q.body q.single

end GI.Vector.Homogeneous.Terminal.Lift
