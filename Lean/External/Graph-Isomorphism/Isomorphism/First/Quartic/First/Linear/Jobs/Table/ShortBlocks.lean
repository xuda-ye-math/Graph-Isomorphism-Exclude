module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Matched

@[expose] public section

/-!
# All short blocks of a primitive layer

A parent transporter exists in every current quotient action. The
search for a child matching remains a real test. Failure finishes the
cell with no request. Success forwards precisely the assigned script.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.Tables GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable {k : ℕ}

namespace Focus

variable {x : Session} (z : Focus x) (hd : 5 ≤ x.d) (U : PrimitiveService x.r x.d k)
    (h : z.q ≤ x.d)

abbrev shortPrice := z.p.prepare x.R z.a x.t * x.t.measure x.R ^ x.r.operation

theorem short_eq (h : z.q ≤ x.d) : z.job hd U =
    .charge z.shortPrice (z.p.align x.R z.a z.c z.u x.r x.t h) := by
  change z.p.resolve x.R z.a z.b z.c x.t _ _ _ U = _
  rw [Layer.resolve,dite_eq_left h,Layer.expand,z.found]

theorem failure (h : z.q ≤ x.d) (e : z.permutation = none) :
    z.job hd U = .charge z.shortPrice (.done none) := by
  rw [z.short_eq hd U h,Layer.align]
  split
  · rfl
  · rename_i m hm
    exact (Option.some_ne_none _ (hm.symm.trans e)).elim

theorem success (h : z.q ≤ x.d) (π : Perm z.q) (e : z.permutation = some π) :
    z.job hd U = .charge z.shortPrice (z.send h (z.grid.success e)) := by
  rw [z.short_eq hd U h,Layer.align]
  split
  · rename_i hn
    exact (Option.some_ne_none _ (e.symm.trans hn)).elim
  · rename_i m hm
    have eq : m = π := Option.some.inj (hm.symm.trans e)
    subst π
    rfl

end Focus

variable {α : Type} {Γ : Context α} {x : α → Session} {z : ∀ i, Focus (x i)}

theorem Selected.short (data : Selected Γ x z)
    (hd : ∀ i, 5 ≤ (x i).d) (U : ∀ i, PrimitiveService (x i).r (x i).d k)
    (h : ∀ i, (z i).q ≤ (x i).d)
    (live : Ready Γ x (fun i => (z i).job (hd i) (U i))) :
    Executes Γ x (fun i => (z i).job (hd i) (U i)) := by
  apply Plays.option (z := fun i => (z i).permutation) data.missing
  · intro β e miss
    apply Plays.congr (Plays.done (Word.bit (Γ.reindex e) false))
    · intro i
      dsimp only
      rw [(z (e i)).failure (hd (e i)) (U (e i)) (h (e i)) (miss i)]
      rfl
    · intro i
      dsimp only
      rw [(z (e i)).failure (hd (e i)) (U (e i)) (h (e i)) (miss i)]
      rfl
  intro β e π found
  let a := fun i => (z (e i)).grid.success (found i)
  have eq := fun i => (z (e i)).success (hd (e i)) (U (e i)) (h (e i)) (π i) (found i)
  have port := (live.reindex e).restrict
    (fun i => (x (e i)).used ((z (e i)).send (h (e i)) (a i))) (by
      intro i w hw
      dsimp only
      rw [eq i]
      exact hw)
  have showInput := (data.reindex e).filled π found
  have run := (data.reindex e).send (fun i => h (e i)) a showInput port
  apply Plays.congr run
  · intro i
    dsimp only
    rw [eq i]
    rfl
  · intro i
    dsimp only
    rw [eq i]
    rfl

end GI.Quartic.TableRAM

