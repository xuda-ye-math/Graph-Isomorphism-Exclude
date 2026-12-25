module

public import GIModel.Encoding

@[expose] public section

/-!
# Deciding whether a supplied table is a graph witness

The table need not be bijective. Equality and adjacency are both tested
on all ordered pairs. The positive output recovers the actual forward
map supplied by the caller.
-/

namespace GI

variable {n : Nat} {r t : Rows n} {G H : SimpleGraph (Fin n)}

def PairCheck (r t : Rows n) (f : Fin n → Fin n) (i j : Fin n) : Prop :=
  (f i = f j → i = j) ∧ (j ∈ r i ↔ f j ∈ t (f i))

instance (r t : Rows n) (f : Fin n → Fin n) (i j : Fin n) :
    Decidable (PairCheck r t f i j) := by unfold PairCheck; infer_instance

def checkTable (r t : Rows n) (f : Fin n → Fin n) : Bool :=
  decide (∀ i j, PairCheck r t f i j)

theorem checkTable_iff (hr : Presents r G) (ht : Presents t H) (f : Fin n → Fin n) :
    checkTable r t f = true ↔
      ∃ σ : Equiv.Perm (Fin n), f = ⇑σ ∧ Correct G H (some σ) := by
  rw [checkTable, decide_eq_true_eq]
  constructor
  · intro h
    have inj : Function.Injective f := fun i j => (h i j).1
    let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
    exact ⟨e, rfl, fun i j => ((hr i).2 j).symm.trans
      (((h i j).2).trans ((ht (f i)).2 (f j)))⟩
  · rintro ⟨σ, rfl, ok⟩ i j
    exact ⟨fun h => σ.injective h, ((hr i).2 j).trans ((ok i j).trans ((ht _).2 _).symm)⟩

def checkWitness (r t : Rows n) (w : Bits) : Option (Equiv.Perm (Fin n)) := do
  let f ← ((Codec.label n).vector n).decode w
  if checkTable r t f then Codec.checkPerm f else none

theorem checkWitness_iff (hr : Presents r G) (ht : Presents t H) (w : Bits)
    (σ : Equiv.Perm (Fin n)) :
    checkWitness r t w = some σ ↔ w = (Codec.permutation n).put σ ∧ Correct G H (some σ) := by
  constructor
  · intro h
    unfold checkWitness at h
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i yes
      have eq := (Codec.checkPerm_iff _ _).mp h
      subst f
      obtain ⟨τ, he, ok⟩ := (checkTable_iff hr ht _).mp yes
      have : σ = τ := Equiv.ext (congrFun he)
      subst τ
      exact ⟨((Codec.label n).vector n).decode_iff.mp hf, ok⟩
    · contradiction
  · rintro ⟨rfl, h⟩
    have yes := (checkTable_iff hr ht _).mpr ⟨σ, rfl, h⟩
    change checkWitness r t (((Codec.label n).vector n).put (⇑σ)) = _
    simp [checkWitness, yes, Codec.checkPerm_iff]

end GI
