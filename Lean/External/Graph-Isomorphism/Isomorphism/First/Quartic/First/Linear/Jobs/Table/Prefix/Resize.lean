module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Portion

@[expose] public section

/-!
# Pulling the physical route through an enlargement

The mapping changes a price certificate. Each request accounts for
exactly one occurrence in the old trace. The result is read using the
same action, including when the input generators were padded.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

namespace SessionPort

structure Level where
  d : ℕ
  s : ℕ
  G : Type
  [group : Group G]
  R : Numbered d s G
  W : Numbered d s G
  same : W.action = R.action
  r : Rates
  t : Tables.Input G
  e : ℕ
  price : t.measure W ≤ (Power.polynomial e).eval (Scales.mk d).P (t.measure R)
  f : Replies R (Power.rates r e) t
  script : (Power.rates r e).Request R t → Script

attribute [instance] Level.group

namespace Level

variable (b : Level)

abbrev outer : Session := ⟨b.d,b.s,b.G,b.R,b.t,Power.rates b.r b.e,b.f,b.script⟩
abbrev send := Power.forward b.R b.r b.t b.e b.price
abbrev changed := Power.induced b.R b.r b.t b.e b.price b.f
abbrev inner : Session := ⟨b.d,b.s,b.G,b.W,b.t,b.r,b.changed,b.script ∘ b.send⟩
abbrev lift {A : Type} (p : b.inner.Program A) :=
  Power.resize b.R b.r b.t b.e b.price p

theorem action (w : b.inner.Request) :
    (w.val.problem.group (addAuxiliary b.W w.val.extra)).action =
    (w.val.problem.group (addAuxiliary b.R w.val.extra)).action := by
  simp only [WreathRequest.group,addAuxiliary,b.same]

theorem response (w : b.inner.Request) :
    b.outer.response (b.send w) = b.inner.response w := by
  change w.val.problem.response (addAuxiliary b.R w.val.extra) (b.f (b.send w)) =
    w.val.problem.response (addAuxiliary b.W w.val.extra) (b.f (b.send w))
  simp only [WreathRequest.response,b.action w]

variable {A : Type} (p : b.inner.Program A)

theorem visible : b.outer.visible (b.lift p) = b.inner.visible p := by
  change (b.lift p |>.requests b.f).flatMap b.script = _
  rw [lift,Power.resize_requests,List.flatMap_map]
  rfl

theorem used (w : b.inner.Request) (hw : b.inner.used p w) :
    b.outer.used (b.lift p) (b.send w) := by
  change b.send w ∈ (b.lift p).requests b.f
  rw [lift,Power.resize_requests]
  exact List.mem_map_of_mem hw

theorem output : (b.lift p).run b.outer.f = p.run b.inner.f :=
  Power.resize_run _ _ _ _ _ _ _

end Level

variable {α : Type} {Γ : Context α} {b : α → Level} {A : α → Type}

theorem resize (p : ∀ i, (b i).inner.Program (A i))
    (h : Route Γ (fun i => (b i).outer) (fun i => (b i).outer.used ((b i).lift (p i)))) :
    Route Γ (fun i => (b i).inner) (fun i => (b i).inner.used (p i)) := by
  refine ⟨h.size,fun i w hw => h.good i _ ((b i).used (p i) w hw),?_⟩
  intro β Δ e inc w live data
  let q := fun j => (b (e j)).send (w j)
  have lift : Payload Δ (fun j => (b (e j)).outer) q := by
    refine ⟨data.count,data.degree,data.gens,?_,?_⟩
    · apply data.left.congr
      intro j
      exact congrArg (fun f => Pullback.coset f (w j).val.problem.left)
        ((b (e j)).action (w j))
    · apply data.right.congr
      intro j
      exact congrArg (fun f => Pullback.coset f (w j).val.problem.right)
        ((b (e j)).action (w j))
  have seen := h.send e inc q (fun j => (b (e j)).used _ _ (live j)) lift
  exact seen.congr (fun _ => rfl) (fun j => (b (e j)).response (w j))

end SessionPort
end GI.Quartic.TableRAM.Primitive

