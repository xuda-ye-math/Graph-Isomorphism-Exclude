module

public import Isomorphism.LogSquared.LocalRAM.MeetingLegs

@[expose] public section

/-! # The two affine continuations are the only remaining interior edges -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace Job

variable {p r : ℕ} {P : Projections c w} {f : Responses}
    {y : α → Job}

open GI.Quartic.OrdinaryRAM (visiblePacket initialVisible AuxWire Reach)
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame
universe i

variable {u l a b m : ℕ} {x : Job} {main : GI.CFSG}

variable (N : Net.{i} x main c w u l a b m)
    (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)

variable (z : x.OrdinaryAt l)

open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.Tasks
variable {v : Internal x.d} {H : Frame v}


open Sweep GI.Faithful.Linked GI.Faithful.Ordinary.Frame.Mixed

namespace Late

variable {size work calls : ℕ}
    (U : Focused.Early.Space x.F c w u size l)
    (T : Focused.TablesAt x.F c w u size work calls) (fee : ℕ)
    (entry : z.frame.Entry H) (ht : H.Exact)
    (pair : GeneratorCoset (v.cover.group × v.cover.group))
    (he : 0 < l) (extra : N.X.Job → Prop)

open Track

structure Design (x : Job) (c : Rules) (w u l a b m : ℕ) where
  size : ℕ
  fee : ℕ
  work : ℕ
  calls : ℕ
  space : Focused.Early.Space x.F c w u size l
  tables : Focused.TablesAt x.F c w u size (Cost.workFee x.j work) (Cost.limit x.j calls)
  pay : fee ≤ Cost.workFee x.j work
  width : max (Focused.Early.exponent l work * 13) (Joined.rate l a work * 16) ≤ b
  count : Focused.Early.exponent l calls * 10 ≤ m

variable (D : Design x c w u l a b m)

abbrev desk := station N h E P f e D.space D.tables D.fee

def Uses := Job.pending N h z =
  installed N h z D.space D.fee (lt_of_lt_of_le (Nat.succ_pos _) N.enough) D.tables D.pay D.width D.count

structure AffineSteps : Prop where
  affine : ∀ q : GI.LogSquared.Affine.Raw.Item z.frame x.hd,
    RawRemaining.direct (.affine q) ∈ asked N h P f e z →
    Keeps N h P f e z extra ((Job.pending N h z).affine q)
  twice : ∀ v' (q : GI.LogSquared.Affine.Raw.Item (z.frame.originalFrame v') x.hd),
    RawRemaining.double v' (.affine q) ∈ asked N h P f e z →
    Keeps N h P f e z extra ((Job.pending N h z).twice v' q)

theorem row_legs (link : Uses N h z D)
    (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (aff : AffineSteps N h P f e z extra) :
    InnerSteps N h P f e z extra ∧
      SeedLegs N h E P f e z ((desk N h E P f e D).requests main) := by
  have he := (lt_of_lt_of_le (Nat.succ_pos _) N.enough)
  refine ⟨⟨?_,?_,aff.affine,aff.twice⟩,?_⟩
  · exact fun q _ => later_keeps N h E P f e z D.space D.fee he extra
      D.tables D.pay D.width D.count link q
  · exact fun v' q _ => copied_keeps N h E P f e z D.space D.fee he extra
      D.tables D.pay D.width D.count link v' q
  exact seeds N h E P f e z D.space D.fee he D.tables D.pay D.width D.count link hf

end Late

end Job

end GI.LogSquared.Wide.Wire
end
