module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Choice

@[expose] public section

/-!
# Connecting the primitive routine to both physical table ports

Reindexing along the installed rate equality preserves the question
and answer bits definitionally. The only semantic restriction is the
one already proved by the overflow test in the selected cell.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables GI.Tables.Fixed

variable {r : Rates} {a : ℕ}

namespace Scene

variable {x : Session} (rate : x.r = Prefix.finalRates r a)
    (hd : 5 ≤ x.d) (aut : Simple.ExceptionalAut.{0} x.d a)
    (z : Focus x) (h : ¬ z.q ≤ x.d) (e : z.scan 10 = none)

def outer (w : (Prefix.finalRates r a).Request x.R x.t) : x.Request :=
  ⟨w.val,by rw [rate]; exact w.property⟩

def ofFocus : Scene r a where
  d := x.d
  s := x.s
  G := x.G
  R := x.R
  t := x.t
  hd := hd
  aut := aut
  y := z.residual h e
  valid := z.valid h e
  f w := x.f (outer rate w)
  script w := x.script (outer rate w)

theorem agree (U : PrimitiveService x.r x.d 10)
    (eq : HEq U (Prefix.service r hd aut)) :
    let y := ofFocus rate hd aut z h e
    let p := z.remaining U h e
    x.visible p = y.x.visible y.solve ∧ x.result p = y.x.result y.solve ∧
      ∀ w, y.x.used y.solve w → x.used p (outer rate w) := by
  cases x
  dsimp only at *
  cases rate
  cases eq_of_heq eq
  exact ⟨rfl,rfl,fun _ hw => hw⟩

end Scene

variable (affine : AffineRuns r a) (direct : DirectRuns r a)
  (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)

include affine direct

theorem residual :
    ResidualRuns (fun d hd => Prefix.service r hd (aut d hd)) := by
  intro α Γ x hd U rate actual z data h e p live
  let y := fun i => Scene.ofFocus (rate i) (hd i) (aut _ (hd i)) (z i) (h i) (e i)
  let q := fun i => y i |>.solve
  have eq := fun i => Scene.agree (rate i) (hd i) (aut _ (hd i)) (z i)
    (h i) (e i) (U i) (actual i)
  have view : Visible Γ y :=
    ⟨⟨data.degree,data.scale,data.input⟩,data.raw⟩
  have port : Ready Γ (fun i => (y i).x) q := by
    refine ⟨⟨live.degree,live.gens⟩,?_,?_⟩
    · intro β Δ f addr he w hw word
      exact live.port f addr he (fun i => Scene.outer (rate (f i)) (w i))
        (fun i => (eq (f i)).2.2 _ (hw i)) word
    · exact fun i w hw => live.good i _ ((eq i).2.2 w hw)
  exact OrdinaryRAM.Regular.Layers.Plays.congr (solve affine direct view port)
    (fun i => (eq i).1.symm) (fun i => (eq i).2.1.symm)

theorem tables :
    Computes (fun d hd => Ordinary.Matching.tables r hd (aut d hd)) :=
  matching r aut (residual affine direct aut)

end GI.Quartic.TableRAM.Primitive

