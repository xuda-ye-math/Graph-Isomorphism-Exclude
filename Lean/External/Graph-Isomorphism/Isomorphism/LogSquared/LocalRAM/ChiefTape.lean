module

public import Isomorphism.LogSquared.LocalRAM.ChiefIteration

@[expose] public section

/-! # Two framed generator lists for each actual factor -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

namespace Refinement

open GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
open GI.RAM.First.Affine.Chart.Seed
open GI.LogSquared.Wide.BuildChain GI.ChiefStep
variable {α : Type} {Γ : Formula.Context α} (v : α → Atom.View)
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (B U : ∀ i, Level (v i))
    (hn : Num Γ (fun i => (v i).n))
    (hg : PermList Γ (fun i => (s i).map (v i).act))
    (hb : Given Γ v B) (hu : Given Γ v U)

section Ranges

variable {A X : Type} (step : X → X) (emit : X → List A)

theorem range_step (k : ℕ) (x : X) :
    (List.range (k+1)).flatMap (fun j => emit (step^[j] x)) =
      emit x ++ (List.range k).flatMap (fun j => emit (step^[j] (step x))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [@List.range_succ (k+1), List.flatMap_append, ih, @List.range_succ k,
      List.flatMap_append, List.append_assoc, List.flatMap_singleton,
      List.flatMap_singleton, Function.iterate_succ_apply]

theorem range_stop (k : ℕ) (x : X) (hf : step x = x) (he : emit x = []) :
    (List.range k).flatMap (fun j => emit (step^[j] x)) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [range_step, hf, he, List.nil_append, ih]

end Ranges

section Tape
variable {G : Type} [Group G] {b n : ℕ} (a : G →* Perm n)

def nodeCode (l : List G) : Bits := (Codec.permutation n).list.put (l.map a)

def record (l u : List G) : Bits :=
  Driver.frame (nodeCode a l) ++ Driver.frame (nodeCode a u)

def tape : {K : Subgroup G} → Chain G b K → Bits
  | _, .top => []
  | _, @Chain.step _ _ _ _ _ _ _ A tail => record a A.lower A.upper ++ tape tail

end Tape

section State
variable (w : Atom.View) [Finite w.G] (l : List w.G) (hl : listGroup l = ⊤) (A : Level w)

open scoped _root_.Classical in
def emit : Bits :=
  if ⊤ ≤ A.group then [] else record w.act A.gens (tick w l hl A).gens

theorem empty_finish {k : ℕ} (he : A.group = ⊤) :
    tape w.act (BuildChain.finish A (k := k) he).chain = [] := by
  change tape w.act (he.symm ▸ (Chain.top : Chain w.G (Fintype.card w.X) ⊤) :
    Chain w.G (Fintype.card w.X) A.group) = []
  generalize A.group = K at *
  subst K
  rfl

end State

end Refinement

end GI.LogSquared.Wide.Wire.TablesRun
end
