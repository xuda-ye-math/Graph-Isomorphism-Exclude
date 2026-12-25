module

public import Isomorphism.LogSquared.LeafRAM.SlotLine

@[expose] public section

/-! # One complete survey, with the alternating cases detected internally

The extra column has one tag per active nonabelian row, in catalog order.
A positive tag carries the letter generators, the paired dual matrices and
a minimizing covector. A negative tag certifies that the corresponding
simple quotient is not an alternating group of degree at least seven.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Module GI.LogSquared.Alphabet GI.LogSquared.QuotientChief

namespace Root
variable (x : Root)

abbrev Index := Fin x.chief.activeRows.length

abbrev isAlternating (r : x.Index) :=
  GI.Simple.NaturalAlternating (x.slotCover (x.chief.activeRows.get r)).denote

abbrev alt (r : x.Index) (h : x.isAlternating r) : AlternatingRow := ⟨x,r,h⟩

def extra (r : x.Index) : Bits :=
  if h : x.isAlternating r then
    let z := (x.alt r h).dual
    true :: (Driver.frame z.request ++ z.answer)
  else [false]

def surveyOutput := Driver.frame x.withSlots ++ fields (List.ofFn x.extra)

theorem negative (r : x.Index) : x.extra r = [false] ↔ ¬ x.isAlternating r := by
  unfold extra
  split <;> simp_all

theorem positiveRow (r : x.Index) (h : x.isAlternating r) :
    let u := x.alt r h
    ∃ (j : Fin (u.model.count+1)) (φ : Dual u.K u.X),
      u.dual.Correct j φ ∧
      2 ^ j.val * Nat.choose u.model.count j.val ≤ x.width u.a ^ 32 ∧
      x.extra r = true :: (Driver.frame u.dual.request ++ u.dual.reply j φ) := by
  let u := x.alt r h
  obtain ⟨φ,hφ,e⟩ := u.dual.answer_spec
  have p := hφ.2.2.2.1
  rw [u.dimension] at p
  refine ⟨u.dual.chosen,φ,hφ,p,?_⟩
  rw [extra,dite_eq_left h]
  exact congrArg (fun w => true :: (Driver.frame u.dual.request ++ w)) e

variable {z : α → Root} (w : Word Γ (fun i => (z i).packet))
    (r : ∀ i, (z i).Index) (hr : Num Γ (fun i => (r i).val))
include w hr

theorem extraRead : Word Γ (fun i => (z i).extra (r i)) := by
  let j := fun i => (z i).chief.activeRows.get (r i)
  let q := fun i => (z i).slotCover (j i)
  let _ : ∀ i, IsSimpleGroup (q i).denote := fun i => ((z i).slotIso (j i)).isSimpleGroup
  let _ : ∀ i, Group.IsPerfect (q i).denote := fun i =>
    Group.IsPerfect.ofSurjective (f := ((z i).slotIso (j i)).symm.toMonoidHom)
      ((z i).slotIso (j i)).symm.surjective
  have m := slotInput (z := z) w j ⟨r,hr,fun _ => rfl⟩
  let P := fun i => (z i).isAlternating (r i)
  apply cases_word (P := P) (Seven.flag (QuotientChief.read (z := q) m))
  · let f := @Subtype.val α P
    let a := fun i : Subtype P => (z (f i)).alt (r (f i)) i.2
    have t : AlternatingRow.Access (Γ.reindex f) a := ⟨w.reindex f,hr.reindex f⟩
    have d := ShortDual.SlotInput.read (fun i => (a i).dual) t.dualInput
    have result := d.choose.put.append
      ((d.solution (fun i => (a i).dual.chosen) d.choose).drop (Num.const _ 1))
    apply Word.congr ((Word.bit _ true).append ((Fields.frame_word t.dualInput).append result))
    intro i
    rw [extra,dite_eq_left (show P i.1 from i.2)]
    rfl
  apply Word.congr (Word.bit _ false)
  intro i
  exact ((negative _ _).mpr i.2).symm

omit w hr in
theorem surveyRead {e : α → Root} (v : Word Γ (fun i => (e i).packet)) :
    Word Γ (fun i => (e i).surveyOutput) := by
  have t := data (z := e) v
  have a : Word Γ (fun i => (e i).reply) :=
    (Fields.frame_word (readField (z := e) v)).append
      ((Fields.frame_word t.project).append (t.child.dimension.put.append t.child.write))
  have all := (Fields.frame_word a).append (catalogRead (w := e) v)
  let n := fun i => (e i).chief.activeRows.length
  refine (Fields.frame_word all).append (Fields.tabulate (n := n)
    (f := fun i => (e i).extra) (layers (z := e) v).activeLength ?_)
  exact extraRead (z := fun v : Σ i, Fin (n i) => e v.1)
    (v.liftFin n) Sigma.snd (Num.finIndex Γ n)

omit w hr in
theorem surveyCost : CoreRAM.Polynomial packet surveyOutput := by
  apply CoreRAM.polynomial
  intro α Γ e v
  exact surveyRead (e := e) v

/-- An exact classification and covector for every designated row, in
addition to the presentation and matrices of each nonabelian factor. -/
structure SurveySpec : Prop where
  nodup : x.chief.activeRows.Nodup
  full : ∀ a, a ∈ x.chief.activeRows ∧ x.SlotSpec a
  product : ∏ a, x.width a ≤ x.delta
  absent : ∀ r, x.extra r = [false] ↔ ¬ x.isAlternating r
  present : ∀ r (h : x.isAlternating r),
    let u := x.alt r h
    ∃ (j : Fin (u.model.count+1)) (φ : Dual u.K u.X),
      u.dual.Correct j φ ∧
      2 ^ j.val * Nat.choose u.model.count j.val ≤ x.width u.a ^ 32 ∧
      x.extra r = true :: (Driver.frame u.dual.request ++ u.dual.reply j φ)

omit w hr in
theorem survey :
    ∃ (P : Program) (b : ℕ), ∀ x : Root, x.SurveySpec ∧
      RunsIn P x.packet x.surveyOutput ((x.packet.length+2)^b) := by
  obtain ⟨P,b,f⟩ := surveyCost
  exact ⟨P,b,fun x => ⟨⟨x.chief.activeRows_spec.nodup,
      fun a => ⟨x.chief.activeRows_spec.full a,x.verified a⟩,
      x.dimensions.2.2.2,x.negative,x.positiveRow⟩,f x⟩⟩

end Root

end GI.LogSquared.Wide.Wire.LeafPlay
end
