module

public import Isomorphism.LogSquared.FrameRAM.StrataWalk

@[expose] public section

/-! # Equality on both lists separates the entire acting group -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
variable {I J S : Type} {T : I → Type} {U : J → Type}
    [Group S] [∀ j, Group (T j)] [∀ j, Group (U j)]
    (d : RegularOrder U Unit) (a : RegularOrder T (Fin d.degree))
    (u : S →* Full T (Fin d.degree)) (v : S →* Full U Unit)
    (hu : Function.Injective u) (sync : ∀ x, (u x).2 = d.action (v x))

include hu sync in
theorem separate (x y : S) (hx : ∀ j, label u j x = label u j y)
    (hy : ∀ j, label v j x = label v j y) : x = y := by
  have e : v x = v y := Prod.ext (funext hy) (Subsingleton.elim _ _)
  exact hu (Prod.ext (funext hx) (by rw [sync,sync,e]))

variable [∀ i, Fintype (T i)] [∀ j, Fintype (U j)]
    [∀ i, DecidableEq (T i)] [∀ j, DecidableEq (U j)]

variable (p : Coupling.Pair S)

def both := listed d.sites (label v) (ListedPair.listed a.sites (label u) p)

def result := BudgetTest.shorten groupMember
  ((both d a u v p).map (GeneratorCoset.project (MonoidHom.fst _ _)))

include hu sync in
theorem exact_result : answers (result d a u v p) = p.solutions := by
  have h (b : Option (GeneratorCoset (S × S))) :
      answers (b.map (GeneratorCoset.project (MonoidHom.fst S S))) = Prod.fst '' answers b := by
    cases b with
    | none => exact (Set.image_empty _).symm
    | some c => exact GeneratorCoset.project_correct _ _
  rw [result,BudgetTest.shorten_exact _ groupMember_spec,h,both]
  ext x
  constructor
  · rintro ⟨⟨a₁,b₁⟩,g,rfl⟩
    obtain ⟨hp,hq⟩ := (exact_listed _ _ _ _).mp g
    obtain ⟨hl,hr,hf⟩ := (ListedPair.exact_listed _ _ _ _).mp hp
    have e := separate d u v hu sync a₁ b₁ hf hq
    subst b₁
    exact ⟨hl,hr⟩
  intro hx
  exact ⟨(x,x),(exact_listed _ _ _ _).mpr
    ⟨(ListedPair.exact_listed _ _ _ _).mpr ⟨hx.1,hx.2,fun _ => rfl⟩,fun _ => rfl⟩,rfl⟩

def solve (hu : Function.Injective u) (sync : ∀ x, (u x).2 = d.action (v x))
    (p : Coupling.Pair S) : p.Reply :=
  let _ := Finite.of_injective _ (a.faithful.comp hu)
  ⟨result d a u v p,exact_result d a u v hu sync p,
    BudgetTest.shorten_limit _ groupMember_spec _⟩

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
