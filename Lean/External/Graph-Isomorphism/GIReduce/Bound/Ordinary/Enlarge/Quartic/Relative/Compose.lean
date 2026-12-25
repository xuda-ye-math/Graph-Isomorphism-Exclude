module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Stage

@[expose] public section

/-!
# Composition on the common permutation cover

Only replies to issued questions need to be valid. The continuation
must respect its cost limits for every preceding answer. Its output
condition can assume that the preceding answer was correct.
-/

namespace GI.Vector.Homogeneous.Terminal.Stage

open GI.Faithful GI.Tables GI.Bound

variable {d n k s w c w' c' : ℕ} {G L α β : Type} [Group G] [Group L]
    {r : Rates} {R : Numbered k s G} {μ : G →* L} {good : α → Prop} {result : β → Prop}

def done (a : α) (h : good a) : Stage d n r R μ good 0 0 where
  body := .done a
  valid _ _ := h
  priced _ := ⟨le_rfl,le_rfl,fun _ hz => False.elim (List.not_mem_nil hz)⟩

variable (x : Stage d n r R μ good w c)

def widen (hw : w ≤ w') (hc : c ≤ c') : Stage d n r R μ good w' c' where
  body := x.body
  valid := x.valid
  priced f := ⟨(x.priced f).1.trans hw,(x.priced f).2.1.trans hc,(x.priced f).2.2⟩

def charge (u : ℕ) : Stage d n r R μ good (u+w) c where
  body := .charge u x.body
  valid := x.valid
  priced f := ⟨Nat.add_le_add_left (x.priced f).1 u,(x.priced f).2⟩

def bind (t : ∀ a, Stage d n r R μ (fun b => good a → result b) w' c') :
    Stage d n r R μ result (w+w') (c+c') where
  body := x.body.bind fun a => (t a).body
  valid f hf := by
    rw [Query.requests_bind] at hf
    rw [Query.run_bind]
    exact (t _).valid f (fun z hz => hf z (List.mem_append_right _ hz))
      (x.valid f fun z hz => hf z (List.mem_append_left _ hz))
  priced f := by
    have hx := x.priced f
    have ht := (t (x.body.run f)).priced f
    simp only [Query.Within,Query.localCost_bind,Query.requests_bind,List.length_append]
    refine ⟨Nat.add_le_add hx.1 ht.1,Nat.add_le_add hx.2.1 ht.2.1,?_⟩
    intro z hz
    exact (List.mem_append.mp hz).elim (hx.2.2 z) (ht.2.2 z)

def map (f : α → β) (hf : ∀ a, good a → result (f a)) : Stage d n r R μ result w c :=
  (x.bind (result := result) (fun a => done (f a) (hf a))).widen
    (Nat.add_zero _).le (Nat.add_zero _).le

def weaken {good' : α → Prop} (h : ∀ a, good a → good' a) : Stage d n r R μ good' w c where
  body := x.body
  valid f hf := h _ (x.valid f hf)
  priced := x.priced

end GI.Vector.Homogeneous.Terminal.Stage
