module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Run

@[expose] public section

/-!
# Reading the accepted generators and simple projections

Restrict the domain to the recovered normal subgroup, lift the base
denominator generators into that subgroup and enumerate its simple
quotients. All three lists retain the order of the board computation.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Service GI.Vector.Affine.Search GI.Abelian.Heavy

variable {α : Type} {Γ : Formula.Context α} (v : α → Atom.View)
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (hn : Num Γ (fun i => (v i).n)) (hg : Shown Γ v s)
    (A B U W : ∀ i, NodeAt (v i)) (ha : Shown Γ v (fun i => (A i).gens))
    (hb : Shown Γ v (fun i => (B i).gens)) (hu : Shown Γ v (fun i => (U i).gens))
    (hw : Shown Γ v (fun i => (W i).gens))


open GI.Abelian.Heavy.Compute.Central

abbrev BoardAt (u : Atom.View) := Board u.G u.X

structure Prepared (Γ : Formula.Context α) (v : α → Atom.View)
    (F : ∀ i, BoardAt (v i)) : Prop where
  domain : ∀ i, (F i).domain = (v i).D
  generators : Shown Γ (fun i => (v i).restrict (F i).W) (fun i => (F i).gens)
  projections : Visible Γ (fun i => (v i).restrict (F i).W) (fun i => (F i).gens)
    (fun i => (F i).factors.maps)

private theorem built (u : Atom.View) (t : List u.G) (ht : listGroup t = ⊤) (N : List u.G)
    (F : BoardAt u) (h : prepare u.D t ht N = some F) :
    let P := Compute.base u.D t ht N
    ∃ W, ∃ hw : Compute.run u.D t ht P = some W, F = setup u.D P W (run_above _ _ _ _ _ hw) := by
  unfold prepare at h
  dsimp only at h ⊢
  split at h
  · contradiction
  next W hw => exact ⟨W,hw,(Option.some.inj h).symm⟩

include hn hg in
theorem prepare_board (N : ∀ i, List (v i).G) (hN : Shown Γ v N)
    (F : ∀ i, BoardAt (v i))
    (hF : ∀ i, prepare (v i).D (s i) (hs i) (N i) = some (F i)) :
    Prepared Γ v F := by
  choose W hw he using fun i => built (v i) (s i) (hs i) (N i) (F i) (hF i)
  let P := fun i => Compute.base (v i).D (s i) (hs i) (N i)
  let h := fun i => run_above _ _ _ _ _ (hw i)
  have hp := base v s hs hn hg N hN
  have hu := accepted v s hs hn hg P W hp hw
  have hl := inside v P W hp h
  let U := fun i => (v i).restrict (W i).group
  have hg' : Shown Γ U (fun i => Compute.full (W i)) :=
    expand (v := v) (fun i => (W i).group) (fun i => (W i).generated) hu
  have hm := enumerates U _ (fun i => Compute.generated (W i))
    (fun i => Compute.inside (P i) (W i) (h i)) hn hg' hl
  have eq : F = fun i => setup (v i).D (P i) (W i) (h i) := funext he
  rw [eq]
  exact ⟨fun _ => rfl,hg',hm⟩

namespace Prepared

variable {v} {F : ∀ i, BoardAt (v i)}

theorem liftFin (h : Prepared Γ v F) (m : α → ℕ) :
    Prepared (Γ.bindFin m) (fun z => v z.1) (fun z => F z.1) := by
  refine ⟨fun z => h.domain z.1,h.generators.liftFin m,⟨h.projections.count.liftFin m,?_⟩⟩
  refine h.projections.items.pull (Δ := (Γ.bindFin m).bindFin fun z => (F z.1).factors.maps.length)
    (fun z => ⟨z.1.1,z.2⟩)
    (fun j => match j with | none => none | some j => some (some j)) ?_
  rintro (_|_) _ <;> rfl

end Prepared
end GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

