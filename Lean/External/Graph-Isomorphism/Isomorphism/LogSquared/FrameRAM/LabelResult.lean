module

public import Isomorphism.LogSquared.FrameRAM.TailExact

@[expose] public section

/-! # Solve the original intersection and return a compressed coset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models
variable {I S : Type} {T : I → Type} [Group S] [∀ j, Group (T j)]
    [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)]
    {n m : ℕ} (u : S →* Perm n) (hu : Function.Injective u)
    (s : CoverTable I) (f : ∀ j, S →* T j) (ψ : S →* Perm m)
    (hs : Group.IsSolvable ψ.range)
    (sep : ∀ x y, ψ x = ψ y → (∀ j, f j x = f j y) → x = y)
    (p : Coupling.Pair S)

def paired := Tail.narrow u hu ψ hs (listed s f p)
def output := BudgetTest.shorten groupMember
  ((paired u hu s f ψ hs p).map (GeneratorCoset.project (MonoidHom.fst _ _)))

include sep in
theorem exact_output : answers (output u hu s f ψ hs p) = p.solutions := by
  have h (a : Option (GeneratorCoset (S × S))) :
      answers (a.map (GeneratorCoset.project (MonoidHom.fst S S))) = Prod.fst '' answers a := by
    cases a with
    | none => exact (Set.image_empty _).symm
    | some c => exact GeneratorCoset.project_correct _ _
  rw [output,BudgetTest.shorten_exact _ groupMember_spec,h,paired,Tail.exact_narrow]
  ext x
  constructor
  · rintro ⟨⟨a,b⟩,⟨he,hc⟩,rfl⟩
    obtain ⟨hl,hr,hf⟩ := (exact_listed s f p (a,b)).mp hc
    have hab := sep a b he hf
    subst b
    exact ⟨hl,hr⟩
  intro hx
  exact ⟨(x,x),⟨rfl,(exact_listed s f p _).mpr ⟨hx.1,hx.2,fun _ => rfl⟩⟩,rfl⟩

def solve (agree : ∀ x y, ψ x = ψ y → (∀ j, f j x = f j y) → x = y) : p.Reply :=
  let _ := Finite.of_injective _ hu
  ⟨output u hu s f ψ hs p,exact_output u hu s f ψ hs agree p,
    BudgetTest.shorten_limit _ groupMember_spec _⟩

end GI.LogSquared.FrameRAM.ListedPair
end
