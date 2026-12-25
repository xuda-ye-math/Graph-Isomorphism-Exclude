module

public import GIMachine.Quartic.Affine.Nonprincipal.Result
public import GIMachine.Quartic.Affine.Nonunit.Find
public import GIMachine.Quartic.Affine.Probe.Interface
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Origin
public import GIReduce.Bound.Ordinary.Elementary.Screen

@[expose] public section

/-!
# A screen for a large affine leaf

The first bit marks a residual equation. The second bit of a residual
equation distinguishes a principal origin from a perfect-section seed.
The three fields of the seed are copied in the exact caller order.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route

open GI.RAM GI.RAM.Formula GI.Faithful GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.Quartic.Aligned.Common

section

variable {p d m c : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {x : GI.Vector.Affine.Job M}
    (u : M.G →* Perm m)

def shape : x.Shape → Bits
  | .linear y _ => false :: row M.coords y
  | .perfect w _ =>
    let t := Codec.permutation m
    true :: (t.list.put (w.lower.gens.map u) ++ t.list.put (w.upper.gens.map u) ++
      t.put (u w.seed))

def summary : x.Reply ⊕ (x.Shape × PLift (x.WideOrbit c)) → Bits
  | .inl a => false :: Solvable.reply u a.answer
  | .inr (s,_) => true :: shape u s

def convert (w : Bits) : Bits :=
  let r := w.drop 1
  if w.headD false then
    true :: true :: (Fields.first r ++ Fields.first (Fields.skip r) ++
      Fields.first (Fields.skip (Fields.skip r)))
  else false :: Fields.first r

theorem first_last (w : Bits) : Fields.first (Driver.frame w) = w :=
  (congrArg Fields.first (List.append_nil (Driver.frame w)).symm).trans (Fields.first_frame w [])

omit [DecidableEq P] in
theorem converted (w : x.Reply ⊕ x.Seed) (hn : ¬ GI.Vector.Affine.Principal M.action x.f)
    (hc : PLift (x.WideOrbit c)) :
    convert (Nonprincipal.dispatch u w) =
      summary u (w.map id (fun y => (.perfect y hn,hc))) := by
  cases w with
  | inl a =>
    change false :: Fields.first (Driver.frame (Solvable.reply u a.answer)) = false :: Solvable.reply u a.answer
    rw [first_last]
  | inr y =>
    simp only [convert,Nonprincipal.dispatch,Nonprincipal.seedBytes,List.drop_succ_cons,
      List.drop_zero,List.headD_cons,ite_true,Fields.first_frame,Fields.skip_frame,first_last]
    rfl

def checkOrigin (x : GI.Vector.Affine.Job M) (hs : M.action.Simple) : Bits :=
  match he : x.origin with
  | some y => true :: false :: row M.coords y
  | none => convert (Nonprincipal.dispatch u (x.first hs (x.origin_none he)).out)

theorem screen_eq (x : GI.Vector.Affine.Job M) (hs : M.action.Simple) (c : ℕ) :
    let z := Probe.output u (x.probe c)
    (if z.headD false then checkOrigin u x hs else z) =
      summary u (x.screen c hs).out := by
  dsimp only [GI.Vector.Affine.Job.screen]
  cases x.probe c with
  | inl a => rfl
  | inr t =>
    change checkOrigin u x hs = _
    dsimp only [checkOrigin]
    split
    · rename_i y hy
      split
      · rename_i z hz
        cases Option.some.inj (hy.symm.trans hz)
        rfl
      · rename_i hz
        cases hy.symm.trans hz
    · rename_i hy
      split
      · rename_i z hz
        cases hy.symm.trans hz
      · exact converted u _ _ t

end

variable {α : Type} {Γ : Formula.Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, GI.Vector.Affine.Job (M a)}
    (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a)) (hs : ∀ a, (M a).action.Simple)

theorem convert_word {w : α → Bits} (hw : Word Γ w) :
    Word Γ (fun a => convert (w a)) := by
  have r := hw.drop (Num.const Γ 1)
  have a := Fields.first_word r
  have b := Fields.first_word (Fields.skip_word r)
  have c := Fields.first_word (Fields.skip_word (Fields.skip_word r))
  exact hw.iteTop ((Word.const Γ [true,true]).append ((a.append b).append c))
    ((Word.const Γ [false]).append a)

include h v

theorem check_origin :
    Word Γ (fun a => checkOrigin (u a) (x a) (hs a)) := by
  apply GI.RAM.Quartic.Nonunit.by_result (cs := fun a => (M a).coords.tests)
    (fun a => (x a).origin) h.origin
  · intro β f he
    have hw := Nonprincipal.first (h.reindex f) (fun a => v (f a))
      (fun a => hs (f a)) (fun a => (x (f a)).origin_none (he a))
    apply (convert_word hw).congr
    intro a
    unfold checkOrigin
    split
    · rename_i y hy
      cases (he a).symm.trans hy
    · rfl
  · intro β f y he hy
    apply ((Word.const _ [true,false]).append hy).congr
    intro a
    unfold checkOrigin
    split
    · rename_i z hz
      cases Option.some.inj ((he a).symm.trans hz)
      rfl
    · rename_i hz
      cases (he a).symm.trans hz

theorem screen (probe : Probe.Computes) {c : α → ℕ} (hc : Num Γ c) :
    Word Γ (fun a => summary (u a) ((x a).screen (c a) (hs a)).out) := by
  have hw := probe h v hc
  exact (hw.iteTop (check_origin h v hs) hw).congr fun a => screen_eq (u a) (x a) (hs a) (c a)

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route
