module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Branches

@[expose] public section

/-! # A common encoding of the three successful recognition paths -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks (Catalogue)
open GI.Abelian.Realize GI.Height.Compute GI.Tables.Label.Decode
namespace Work
variable (z : Problem) (t : Request z)

def encode {k : ℕ} (e : (seed z t).T ≃* Alt k) :=
  Codec.nat.put k ++ (Codec.permutation k).list.put
    ((seed z t).generators.map fun g => (e g).val)

def code : Factors.Choice (seed z t) → Bits
  | .letters _ e => encode z t e
  | .other _ => []

abbrev output := code z t (Factors.recognize (seed z t))

def book : Catalogue where
  v := FactorPlay.Display.image (part z t) (seed z t)
  finite := Finite.of_injective _ (FactorPlay.Display.image (part z t) (seed z t)).faithful
  s := (seed z t).generators
  hs := (seed z t).generates
  cap := Nat.card (seed z t).T
  bound := le_rfl


theorem packed (a : Chart z t) : output z t = encode z t a.e := by
  unfold output
  rw [a.picked]
  rfl

theorem large (h : (book z t).degree ≠ 0) :
    output z t = encode z t ((book z t).chart h).z.recognize := by
  have ha : detected z t = some (book z t).degree := (book z t).large h
  dsimp only [output,Factors.recognize]
  split
  · rename_i k hk
    have he : k = (book z t).degree := Option.some.inj (hk.symm.trans ha)
    subst k
    dsimp only [code]
    let _ := (seed z t).equality
    apply congrArg (fun p : Recognition.Sample (seed z t).T (book z t).degree => encode z t p.recognize)
    apply Catalogue.sample_eq
    · change (book z t).s = (book z t).s.map id
      rw [List.map_id]
    rfl
  rename_i fail
  exact (Option.some_ne_none _ (ha.symm.trans fail)).elim

end Work

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
