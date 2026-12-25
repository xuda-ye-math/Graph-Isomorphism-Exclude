module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Board
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Computes

@[expose] public section

/-!
# Passing the physical port through a primitive reduction

The reduction changes only the local price record. Removing this
change on the inside of a computation does not alter the auxiliary
bound on an admissible question. We retain the actual ordered list,
including multiplicities, in both directions.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Session

variable (x : Session) {r : Rates} {k : ℕ} (e : x.r = PrimitiveCost.rates r k)

def outer (w : r.Request x.R x.t) : x.Request :=
  ⟨w.val,by rw [e]; exact w.property⟩

def inner : Session where
  d := x.d
  s := x.s
  G := x.G
  R := x.R
  t := x.t
  r := r
  f w := x.f (x.outer e w)
  script w := x.script (x.outer e w)

variable (hd : 1 ≤ x.d) (M : PrimitiveService r x.d k) (U : Reduction x.r x.d)

abbrev whole := Orbit.combine hd (M.orbitCalls hd x.R x.t)

theorem agreement (a : HEq U (M.reduction hd)) :
    let y := x.inner e
    let p := U.expand x.R x.t
    let q := x.whole hd M
    x.visible p = y.visible q ∧ x.result p = y.result q ∧
      ∀ w, y.used q w → x.used p (x.outer e w) := by
  cases x
  dsimp only at *
  cases e
  cases eq_of_heq a
  exact ⟨rfl,rfl,fun _ h => h⟩

end Session

variable {α : Type} {Γ : Context α} {r : Rates} {k : ℕ}
    {x : α → Session} (e : ∀ i, (x i).r = PrimitiveCost.rates r k)
    (hd : ∀ i, 1 ≤ (x i).d) (M : ∀ i, PrimitiveService r (x i).d k)
    (U : ∀ i, Reduction (x i).r (x i).d)
    (a : ∀ i, HEq (U i) ((M i).reduction (hd i)))

include a

theorem Ready.inside (h : Ready Γ x (fun i => (U i).expand (x i).R (x i).t)) :
    Ready Γ (fun i => (x i).inner (e i)) (fun i => (x i).whole (hd i) (M i)) where
  toBase := ⟨h.degree,h.gens⟩
  port := by
    intro β Δ f addr he w hw hq
    apply h.port f addr he (fun i => (x (f i)).outer (e (f i)) (w i)) _ hq
    intro i
    exact ((x (f i)).agreement _ _ _ _ (a (f i))).2.2 _ (hw i)
  good i w hw := h.good i _ (((x i).agreement (e i) _ _ _ (a i)).2.2 w hw)

theorem Executes.outside
    (run : Executes Γ (fun i => (x i).inner (e i))
      (fun i => (x i).whole (hd i) (M i))) :
    Executes Γ x (fun i => (U i).expand (x i).R (x i).t) :=
  Plays.congr run (fun i => ((x i).agreement (e i) _ _ _ (a i)).1.symm)
    (fun i => ((x i).agreement (e i) _ _ _ (a i)).2.1.symm)

end GI.Quartic.TableRAM

