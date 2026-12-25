module

public import Isomorphism.First.Enumeration.Table.Dispatch
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Port

@[expose] public section

/-!
# Selecting the primitive branch

The input packet and the degree determine the original threshold.
A successful image scan retains the existing coset order. The remaining
case passes the transported generators and the original frame to the
abelian or nonabelian branch according to its computed factor.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Graph.FirstPlans.Frame.Layers (adjustInput adjustOutput backInput backOutput)

variable {α β : Type} {Γ : Context α} {z : α → Scene r a}

structure EnumerationVisible (Γ : Context α) (z : α → Scene r a) : Prop
    extends EnumerationHeader Γ (fun i => (z i).x) where
  raw : Word Γ (fun i => (z i).raw)

theorem EnumerationVisible.weaken (h : EnumerationVisible Γ z) {Δ : Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : EnumerationVisible Δ (fun i => z (e i)) :=
  ⟨h.toEnumerationHeader.weaken inc,h.raw.weaken inc⟩

theorem EnumerationVisible.reindex (h : EnumerationVisible Γ z) (e : β → α) :
    EnumerationVisible (Γ.reindex e) (fun i => z (e i)) := h.weaken ⟨id,fun _ _ => rfl⟩

end GI.Quartic.TableRAM.Primitive

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Tables GI.Tables.Fixed
open GI.Graph.FirstPlans.Frame.Layers (adjust adjustInput adjustOutput backInput backOutput
  packet imageRoutine imageData finderRoutine finderInput firstData abelianInput abelianBit
  abelian_test)

variable {α : Type} {Γ : Context α} {r : Rates} {a : ℕ} {z : α → Scene r a}

namespace EnumerationVisible

variable (v : EnumerationVisible Γ z)

include v

theorem adjusted : Word Γ (fun i => (z i).adjusted) :=
  localWord adjust.forward adjust.A adjust.b
    (fun k i => adjust.forward_run k (z i).y (z i).valid) v.raw

theorem restore (y : ∀ i, Answer (z i).carrier)
    (word : Word Γ (fun i => ShortRead.Pullback.reply (z i).base.action (y i))) :
    Word Γ (fun i => backOutput (z i).y (y i)) :=
  localWord adjust.back adjust.A adjust.b
    (fun k i => adjust.back_run k (z i).y (y i)) (v.raw.append word)

theorem image : Word Γ (fun i => imageData (z i).image) :=
  localWord imageRoutine.program (fun _ => imageRoutine.A) imageRoutine.b
    (fun k i => imageRoutine.run k (z i).task (z i).grid) v.adjusted

theorem threshold : Num Γ (fun i => SplitWork.threshold (z i).image) :=
  v.toEnumerationHeader.limit (fun i => (z i).hd) 13

theorem first : Word Γ (fun i => firstData (z i).factor) := by
  let input := fun i => finderInput (z i).image
  have data : Word Γ input := v.threshold.put.append v.image
  apply localWord finderRoutine.program finderRoutine.A finderRoutine.b _ data
  intro k i u lo hi
  apply (finderRoutine.run k r (z i).hd (z i).aut (z i).image u lo hi).mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [input,finderInput,List.length_append,Codec.nat_length]
  omega

theorem rows : Num Γ (fun i => (z i).degree) :=
  v.first.headField.congr (fun _ => field_zero _ _)

theorem size : Num Γ (fun i => (z i).s) :=
  (read (x := fun i => (z i).x) v.input).1.degree

theorem gens : PermList Γ (fun i => (z i).factor.gens.map (z i).image.P.subtype) :=
  (v.first.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)

theorem test : Num Γ (fun i => bit (IsMulCommutative (z i).factor.U)) := by
  have h := Atom.Grow.isTrivial (v.gens.commutators v.gens v.rows) v.rows
  apply h.congr
  intro i
  let _ := (z i).factor.decideAbelian
  have eq : (abelianInput (z i).factor).abelian = true ↔ IsMulCommutative (z i).factor.U := by
    rw [abelian_test,abelianBit,decide_eq_true_eq]
  exact congrArg bit (propext eq)

end EnumerationVisible
end GI.Quartic.TableRAM.Primitive

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers

def EnumerationAffineRuns (r : Rates) (a : ℕ) : Prop :=
  ∀ {α : Type} {Γ : Context α} (z : α → Scene r a), EnumerationVisible Γ z →
    ∀ h : ∀ i, IsMulCommutative (z i).factor.U,
    Live Γ z (fun i => (z i).affine (h i)) → Runs Γ z (fun i => (z i).affine (h i))

def EnumerationDirectRuns (r : Rates) (a : ℕ) : Prop :=
  ∀ {α : Type} {Γ : Context α} (z : α → Scene r a), EnumerationVisible Γ z →
    ∀ h : ∀ i, ¬ IsMulCommutative (z i).factor.U,
    Live Γ z (fun i => (z i).direct (h i)) → Runs Γ z (fun i => (z i).direct (h i))

variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α} {z : α → Scene r a}
    (affine : EnumerationAffineRuns r a) (direct : EnumerationDirectRuns r a)

include affine direct

theorem enumerationChoose (v : EnumerationVisible Γ z) (h : Live Γ z (fun i => (z i).choose)) :
    Runs Γ z (fun i => (z i).choose) := by
  apply Plays.ifTest v.test
  · intro β e ok
    have eq : (fun i => (z (e i)).choose) = (fun i => (z (e i)).affine (ok i)) :=
      funext (fun i => (z (e i)).yes (ok i))
    have port : Live (Γ.reindex e) (fun i => z (e i)) (fun i => (z (e i)).choose) :=
      h.reindex e
    change Runs (Γ.reindex e) (fun i => z (e i)) (fun i => (z (e i)).choose)
    rw [eq] at port ⊢
    exact affine _ (v.reindex e) ok port
  intro β e no
  have eq : (fun i => (z (e i)).choose) = (fun i => (z (e i)).direct (no i)) :=
    funext (fun i => (z (e i)).no (no i))
  have port : Live (Γ.reindex e) (fun i => z (e i)) (fun i => (z (e i)).choose) :=
    h.reindex e
  change Runs (Γ.reindex e) (fun i => z (e i)) (fun i => (z (e i)).choose)
  rw [eq] at port ⊢
  exact direct _ (v.reindex e) no port

theorem enumerationSolve (v : EnumerationVisible Γ z)
    (h : Ready Γ (fun i => (z i).x) (fun i => (z i).solve)) :
    Executes Γ (fun i => (z i).x) (fun i => (z i).solve) := by
  have port := h.restrict (fun i => (z i).x.used (z i).choose) (by
    intro i w hw
    change w ∈ (z i).solve.requests (z i).f
    rw [← (z i).requests]
    exact hw)
  have call := enumerationChoose affine direct v port
  have out := Plays.finish call
    (v := fun i => Graph.FirstPlans.Frame.Layers.backOutput (z i).y
      ((z i).choose.run (z i).f))
    (fun e ans => (v.reindex e).restore (fun i => (z (e i)).choose.run (z (e i)).f) ans)
  exact Plays.congr out (fun i => congrArg (List.flatMap (z i).script) (z i).requests)
    (fun i => (z i).restored.symm)

end GI.Quartic.TableRAM.Primitive

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables GI.Tables.Fixed

variable {r : Rates} {a : ℕ}

variable (affine : EnumerationAffineRuns r a) (direct : EnumerationDirectRuns r a)
  (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)

include affine direct

theorem enumerationResidual :
    EnumerationResidualRuns (fun d hd => Prefix.service r hd (aut d hd)) := by
  intro α Γ x hd U rate actual z data h e p live
  let y := fun i => Scene.ofFocus (rate i) (hd i) (aut _ (hd i)) (z i) (h i) (e i)
  let q := fun i => y i |>.solve
  have eq := fun i => Scene.agree (rate i) (hd i) (aut _ (hd i)) (z i)
    (h i) (e i) (U i) (actual i)
  have view : EnumerationVisible Γ y :=
    ⟨⟨data.degree,data.scale,data.input⟩,data.raw⟩
  have port : Ready Γ (fun i => (y i).x) q := by
    refine ⟨⟨live.degree,live.gens⟩,?_,?_⟩
    · intro β Δ f addr he w hw word
      exact live.port f addr he (fun i => Scene.outer (rate (f i)) (w i))
        (fun i => (eq (f i)).2.2 _ (hw i)) word
    · exact fun i w hw => live.good i _ ((eq i).2.2 w hw)
  exact OrdinaryRAM.Regular.Layers.Plays.congr (enumerationSolve affine direct view port)
    (fun i => (eq i).1.symm) (fun i => (eq i).2.1.symm)

theorem enumerationTables :
    EnumerationComputes (fun d hd => Ordinary.Matching.tables r hd (aut d hd)) :=
  enumerationMatching r aut (enumerationResidual affine direct aut)

end GI.Quartic.TableRAM.Primitive
