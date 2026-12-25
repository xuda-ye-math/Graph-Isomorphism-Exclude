module

public import GITheory.Auxiliary.SingleExponential.Central.Bundle

@[expose] public section

/-!
# Exactness of the shared operator family

An equivariant partition of the original space supplies the identification
with a product. Only the auxiliary summands need the binary labels.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Encoding

open Module

variable {F G Ω Q : Type} [Field F] [Group G] [Fintype Q] [DecidableEq Q]
    {U : Q → Type} [∀ q, AddCommGroup (U q)] [∀ q, Module F (U q)]
    {r : ℕ} (tag : Q → Fin r → Bool) (ht : Function.Injective tag)
    {ρ : RightAction G Ω} {ops : ∀ q, Ω → End F (U q)}

variable {W : Q → Type} [∀ q, AddCommGroup (W q)] [∀ q, Module F (W q)]
    {S : Type} [AddCommGroup S] [Module F S] (e : S ≃ₗ[F] (∀ q, W q))
    {ι : ∀ q, W q →ₗ[F] U q} {allow : ∀ q, G → End F (W q) → Prop}
    {permit : G → End F S → Prop}

def includeAll (ι : ∀ q, W q →ₗ[F] U q) := (LinearMap.piMap ι).comp e.toLinearMap

def collect (A : ∀ q, End F (W q)) : End F S :=
  e.symm.toLinearMap.comp ((LinearMap.piMap A).comp e.toLinearMap)

omit [Fintype Q] [DecidableEq Q] in
theorem collect_apply (A : ∀ q, End F (W q)) (s : S) (q : Q) :
    e (collect e A s) q = A q (e s q) := by
  change e (e.symm (LinearMap.piMap A (e s))) q = _
  rw [e.apply_symm_apply]
  rfl

omit [Fintype Q] in
theorem components (A : ∀ q, End F (W q)) (B : ∀ q, End F (U q)) :
    Over (includeAll e ι) (collect e A) (LinearMap.piMap B) ↔ ∀ q, Over (ι q) (A q) (B q) := by
  change (∀ s, (fun q => B q (ι q (e s q))) = fun q => ι q (e (collect e A s) q)) ↔ _
  simp only [collect_apply]
  constructor
  · intro h q w
    have he := congrFun (h (e.symm (Pi.single q w))) q
    simpa using he
  exact fun h s => funext fun q => h q (e s q)

include ht in
theorem parallel (h : ∀ q, Exact ρ (ops q) (ι q) (allow q))
    (hd : ∀ g V, permit g V ↔ ∃ A, (∀ q, allow q g (A q)) ∧ V = collect e A) :
    Exact (extra r ρ) (bundle tag ops) (includeAll e ι) permit := by
  refine ⟨fun s t he => e.injective (funext fun q => (h q).injective (congrFun he q)),?_,?_,?_⟩
  · intro g V hv
    obtain ⟨B,rfl,hb⟩ := (bundle_iff tag ht _ _).mp hv
    choose A ha he using fun q => (h q).restrict (hb q)
    exact ⟨_,(hd g _).mpr ⟨A,ha,rfl⟩,(components e A B).mpr he⟩
  · intro g V hv
    obtain ⟨A,ha,rfl⟩ := (hd g _).mp hv
    choose B hb he using fun q => (h q).extend (ha q)
    exact ⟨_,(bundle_iff tag ht _ _).mpr ⟨B,rfl,hb⟩,(components e A B).mpr he⟩
  intro g V Z Z' hz hz' he he'
  obtain ⟨B,rfl,hb⟩ := (bundle_iff tag ht _ _).mp hz
  obtain ⟨B',rfl,hb'⟩ := (bundle_iff tag ht _ _).mp hz'
  choose A ha hA using fun q => (h q).restrict (hb q)
  have eq : V = collect e A := by
    apply LinearMap.ext
    intro w
    apply e.injective
    funext q
    apply (h q).injective
    rw [collect_apply,← hA q]
    exact (congrFun (he w) q).symm
  subst V
  have heq : B = B' := funext fun q =>
    (h q).unique (hb q) (hb' q) (hA q) ((components e A B').mp he' q)
  rw [heq]

end GI.Auxiliary.SingleExponential.Central.Encoding
