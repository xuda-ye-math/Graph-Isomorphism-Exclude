module

public import GIReduce.Vector.Execution.Rows
public import GIReduce.Vector.Recursion.Program

@[expose] public section

/-!
# Carrying generated bases through the weighted table

Record the basis before forgetting the alignment, row and generator
list. Restricting to the permitted questions retains the same data.
-/

namespace GI.Position.Batches.Mixed.Annotated

def narrow {Q α : Type*} {A : Q → Type*} {P : Q → Prop} {T : Q → Type*} :
    (p : Query A α) → (h : Only P p) → Annotated T p →
      Annotated (fun q => T q.val) (Only.narrow p h)
  | .done _,_,_ => PUnit.unit
  | .charge _ p,h,d => narrow p h d
  | .ask _ k,h,d => ⟨d.1,fun a => narrow (k a) (h.2 a) (d.2 a)⟩

end GI.Position.Batches.Mixed.Annotated

noncomputable section

namespace GI.Position.Batches.Mixed.Vector

open GI.FiniteAlgebra GI.Tables GI.Selection GI.Primitive BudgetTest Module GI.FiniteAlgebra.Transport

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace Marking

variable (N : Node.{u} G ι P F t) (C : N.Cover)

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]

variable {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)

def Mark : Question C.p N.D N.x → Type (max u w)
  | .inl ⟨i,_,.inr (.inl q)⟩ =>
    {a : N.Coefficients C.p i q // a = N.canonical C.p i q}
  | _ => PUnit

variable (ℓ : N.X → ℕ) (hℓ : ∀ i, Nat.card (N.A.locals (N.A.color i)) ≤ 2^ℓ i)

def markCell (i j : C.p.Index) :
    Annotated (fun q => Mark N C (.inl ⟨i,j,q⟩))
      (N.R.vectorCell C.p N.D N.hc C.covers e N.a N.b N.x N.y
        i j ℓ hℓ) := by
  unfold Presentation.vectorCell
  refine Annotated.assemble _ _ ?_
  intro q
  unfold Presentation.handle Family.vectorBranch
  refine Annotated.link_second _ _ ?_ ?_
  · exact fun _ => PUnit.unit
  rintro ⟨_|g,ha,_⟩
  · exact PUnit.unit
  unfold Family.useSpan Family.vector
  refine Annotated.chain _ _ _ ?_ ?_
  · unfold Context.Corrections.gatherOver
    apply Annotated.gather
    intro u
    let B := C.p.atRow i
    let E := N.R.corrections N.D e N.a N.b N.x B
    let rs := N.R.cyclic B N.D N.b N.x
    have hr := (N.R.cyclic_spec B N.D N.b N.x).2.2
    let w := trim N.A.action B
    let gs := N.D.eligibleGens _ _ _ _ g ha
    have hg : listGroup gs = ⊤ := N.D.eligibleGens_top _ _ _ _ g ha
    have hl : ∀ i, Nat.card (WreathAction.localMap w i).range ≤ 2^t :=
      fun i => (N.A.trimmed_local _ i).trans (N.R.sizes _)
    exact ⟨E.jobBasis N.a N.b rs hr (N.spaceBasis C.p i) gs hg w u.1 t hl,
      E.jobBasis_standard N.a N.b rs hr (N.spaceBasis C.p i) gs hg w u.1 t hl⟩
  · exact fun _ => PUnit.unit

def markEntry (i j : C.p.Index) :
    Annotated (fun q => Mark N C (.inl ⟨i,q⟩))
      (entry N.R C.p N.D N.hc C.covers e N.a N.b N.x N.y ℓ hℓ i j) := by
  unfold entry
  refine Annotated.substitute (P := fun q => Mark N C (.inl ⟨i,j,q⟩)) ?_ _
    (markCell N C e ℓ hℓ i j)
  exact fun _ hq => ⟨hq,fun _ => PUnit.unit⟩

def annotations :
    Annotated (Mark N C)
      (relax N.R C.p N.D N.hc C.covers e N.a N.b N.x N.y ℓ hℓ) := by
  unfold relax
  refine Annotated.link _ _ ?_ (fun _ => PUnit.unit)
  unfold saved
  exact Annotated.grid _ _ (markEntry N C e ℓ hℓ)

def recorded :
    Annotated (fun q : Subtype (Allowed C.p N.D N.x) => Mark N C q.val)
      (certified N.R C.p N.D N.hc C.covers e N.a N.b N.x N.y ℓ hℓ) := by
  unfold certified
  exact Annotated.narrow (T := Mark N C)
    (relax N.R C.p N.D N.hc C.covers e N.a N.b N.x N.y ℓ hℓ)
    (relax_allowed N.R C.p N.D N.hc C.covers e N.a N.b N.x N.y ℓ hℓ)
    (annotations N C e ℓ hℓ)

abbrev Detailed := Σ q : Subtype (Allowed C.p N.D N.x), Mark N C q.val

def script := Annotated.program _ (recorded N C e ℓ hℓ)

variable (f : ∀ q : Detailed N C, Reply C.p N.D N.hc C.covers N.x N.y q.1.val)
    (g : Service C.p N.D N.hc C.covers N.x N.y)
    (he : ∀ q, f q = g q.1)

include he in
theorem run : (script N C e ℓ hℓ).run f =
    (certified N.R C.p N.D N.hc C.covers e N.a N.b N.x N.y ℓ hℓ).run g :=
  Annotated.run f g he (recorded N C e ℓ hℓ)

include he in
theorem requests : ((script N C e ℓ hℓ).requests f).map Sigma.fst =
    (certified N.R C.p N.D N.hc C.covers e N.a N.b N.x N.y ℓ hℓ).requests g :=
  Annotated.requests f g he (recorded N C e ℓ hℓ)

end Marking
end GI.Position.Batches.Mixed.Vector
