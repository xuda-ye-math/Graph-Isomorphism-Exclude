module

public import Isomorphism.LogSquared.RelativeRAM.Class.Tagged
public import Isomorphism.LogSquared.RelativeRAM.Coset.Decide

@[expose] public section

/-! # Supplying the exact ladder interface from the short-class proof -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeClassPlay
open GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.LogSquared.Wide.Wire.RelativeFactorPlay GI.LogSquared.Wide.Wire.RelativeRun
open GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
open GI.RAM.First.Quartic.Inflation GI.RAM.ShortRead

open RelativeCosetPlay
variable {t : α → Tag}

theorem read_chain (s : Screen Γ t) (b : Num Γ (fun i => cap (t i)))
    (u : ∀ i, Adapted (t i)) : Ladder.Access Γ t := by
  let n := fun i => (Ladder.steps (t i)).length
  let A := fun i => (t i).localGroup
  have w := chosen s b u
  have z := fun i => (u i).path
  have d : Num Γ n := depth (T := fun i => (t i).part) (f := fun i => embed (t i))
    s.size (fun i => inject (t i)) A s.sublist (fun i => pick (t i)) w z
  have r := s.size.liftFin n
  have l := s.sublist.liftFin n
  refine ⟨d,⟨r,l,?_⟩,⟨r,l,?_⟩⟩
  · intro β Δ e inc g hg
    let f := Sigma.fst ∘ e
    have q : Inclusion Γ Δ f := ⟨inc.port ∘ some, fun j i => inc.value (some j) i⟩
    exact low (T := fun i => (t (f i)).part) (f := fun i => embed (t (f i)))
      (s.size.weaken q) (fun i => inject (t (f i))) (fun i => A (f i)) (screen_pull s q).sublist
      (fun i => pick (t (f i))) (chosen (screen_pull s q) (b.weaken q) (fun i => u (f i))) (fun i => z (f i))
      (fun i => (e i).2) ((Num.finIndex Γ n).weaken inc) g hg
  intro β Δ e inc g hg
  let f := Sigma.fst ∘ e
  have q : Inclusion Γ Δ f := ⟨inc.port ∘ some, fun j i => inc.value (some j) i⟩
  exact high (T := fun i => (t (f i)).part) (f := fun i => embed (t (f i)))
    (s.size.weaken q) (fun i => inject (t (f i))) (fun i => A (f i)) (screen_pull s q).sublist
    (fun i => pick (t (f i))) (chosen (screen_pull s q) (b.weaken q) (fun i => u (f i))) (fun i => z (f i))
    (fun i => (e i).2) ((Num.finIndex Γ n).weaken inc) g hg

end GI.LogSquared.Wide.Wire.RelativeClassPlay
end
