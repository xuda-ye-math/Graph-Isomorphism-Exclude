module

public import GIReduce.Graph.Generators

@[expose] public section

/-!
# Extracting a witness from a list of final generators

On the two distinguished roots, some element moves the first root if and
only if some generator does. Thus the transporter search only scans the
generator list, even when the full group is much larger.
-/

noncomputable section

namespace GI.Graph

open SimpleGraph Sum

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {R : Set V} {k : ℕ}

section FullStage

variable (h : explored G R k = Set.univ)

/-- When all vertices have been reached, the subtype tags can be removed. -/
def atStage (h : explored G R k = Set.univ) (x : V) : explored G R k :=
  ⟨x, h.symm ▸ Set.mem_univ x⟩

def fullIso (h : explored G R k = Set.univ) (g : stageGroup G R k) : G ≃g G where
  toEquiv := {
    toFun x := (g.val (atStage h x)).val
    invFun x := (g.val.symm (atStage h x)).val
    left_inv x := congrArg Subtype.val (g.val.symm_apply_apply (atStage h x))
    right_inv x := congrArg Subtype.val (g.val.apply_symm_apply (atStage h x)) }
  map_rel_iff' := g.property.adj _ _

def fullStage (h : explored G R k = Set.univ) (f : G ≃g G)
    (hf : ∀ x, f x ∈ R ↔ x ∈ R) : stageGroup G R k :=
  ⟨{ toFun := fun x => atStage h (f x.val)
     invFun := fun x => atStage h (f.symm x.val)
     left_inv := fun x => Subtype.ext (f.symm_apply_apply x.val)
     right_inv := fun x => Subtype.ext (f.apply_symm_apply x.val) },
    ⟨fun x => hf x.val, fun x => iso_color f x.val, fun _ _ => f.map_adj_iff⟩⟩

theorem fullIso_roots (g : stageGroup G R k) (x : V) :
    fullIso h g x ∈ R ↔ x ∈ R := g.property.roots (atStage h x)

end FullStage

section Scan

variable {X : Type*} {K : Subgroup (Equiv.Perm X)} (s : Generators K) (x : X)

def firstMoving : Option K := by
  classical
  exact s.elems.find? fun g => decide (g.val x ≠ x)

theorem firstMoving_some {g : K} (hg : firstMoving s x = some g) : g.val x ≠ x := by
  classical
  unfold firstMoving at hg
  have hm := List.find?_some hg
  exact of_decide_eq_true hm

/-- If all generators fix the point, their closure lies in the point stabilizer. -/
theorem firstMoving_none (h : firstMoving s x = none) (g : K) : g.val x = x := by
  classical
  have hfix : ∀ t ∈ s.elems, t.val x = x := by
    simpa [firstMoving, List.find?_eq_none] using h
  have hsub : K ≤ MulAction.stabilizer (Equiv.Perm X) x := by
    rw [← s.closure_subtype, Subgroup.closure_le]
    rintro _ ⟨t, ht, rfl⟩
    exact hfix t ht
  exact hsub g.property

end Scan

section Pair

variable {r : V} {t : W}
    (h : explored (G ⊕g H) (roots r t) k = Set.univ)
    (s : Generators (stageGroup (G ⊕g H) (roots r t) k))

theorem moving_exchanges (g : stageGroup (G ⊕g H) (roots r t) k)
    (hg : g.val (atStage h (inl r)) ≠ atStage h (inl r)) :
    fullIso h g (inl r) = inr t := by
  have hm := (fullIso_roots h g (inl r)).mpr (by simp [roots])
  have he : fullIso h g (inl r) ≠ inl r := fun e => hg (Subtype.ext e)
  exact Or.resolve_left hm he

/-- Scan for a single generator moving the first root, then read its restriction. -/
def rootWitness (hG : G.Preconnected) (hH : H.Preconnected)
    (h : explored (G ⊕g H) (roots r t) k = Set.univ)
    (s : Generators (stageGroup (G ⊕g H) (roots r t) k)) : Option {f : G ≃g H // f r = t} :=
  match e : firstMoving s (atStage h (inl r)) with
  | none => none
  | some g =>
    let he := moving_exchanges h g (firstMoving_some s _ e)
    some ⟨restrictExchange (fullIso h g) he hG hH, restrictExchange_root _ he hG hH⟩

theorem rootWitness_none_iff (hG : G.Preconnected) (hH : H.Preconnected) :
    rootWitness hG hH h s = none ↔ ¬ ∃ f : G ≃g H, f r = t := by
  constructor
  · intro hnone
    unfold rootWitness at hnone
    split at hnone
    · rename_i e
      rintro ⟨f, hf⟩
      let g := fullStage h (exchange f) (exchange_preserves_roots f hf)
      have hg : exchange f (inl r) = inl r :=
        congrArg Subtype.val (firstMoving_none s _ e g)
      simp at hg
    · contradiction
  · intro hn
    cases rootWitness hG hH h s with
    | none => rfl
    | some f => exact (hn ⟨f.val, f.property⟩).elim

end Pair

end GI.Graph
