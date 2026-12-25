module

public import GIReduce.Graph.Connected
public import GITheory.Graph.Components

@[expose] public section

/-!
# Component comparison table

The rows and columns share one index set of both inputs' components.
A row's first successful position is its class label. Equal multiplicities
pair the components label by label. All isomorphisms used for the final
bijection are read back from the table.
-/

noncomputable section

namespace GI.Graph

open SimpleGraph Sum

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

abbrev Index (G : SimpleGraph V) (H : SimpleGraph W) :=
  G.ConnectedComponent ⊕ H.ConnectedComponent

def carrier : Index G H → Type
  | .inl c => c
  | .inr t => t

def piece : (i : Index G H) → SimpleGraph (carrier i)
  | .inl c => c.toSimpleGraph
  | .inr t => t.toSimpleGraph

theorem piece_connected (i : Index G H) : (piece i).Connected := by
  cases i with
  | inl c => exact c.connected_toSimpleGraph
  | inr t => exact t.connected_toSimpleGraph

abbrev ComponentTable (G : SimpleGraph V) (H : SimpleGraph W) :=
  (i j : Index G H) → Option (piece i ≃g piece j)

def TableExact (T : ComponentTable G H) : Prop :=
  ∀ i j, (T i j).isSome = true ↔ Nonempty (piece i ≃g piece j)

variable [Finite V] [Finite W] {d : ℕ}

instance carrierFinite (i : Index G H) : Finite (carrier i) := by
  cases i <;> simp only [carrier] <;> infer_instance

theorem degreeBound_piece (hG : DegreeBound G d) (hH : DegreeBound H d)
    (i : Index G H) : DegreeBound (piece i) d := by
  cases i with
  | inl c => exact degreeBound_component hG c
  | inr t => exact degreeBound_component hH t

theorem index_size {n : ℕ} (hV : Nat.card V ≤ n) (hW : Nat.card W ≤ n)
    (G : SimpleGraph V) (H : SimpleGraph W) : Nat.card (Index G H) ≤ n + n := by
  rw [Nat.card_sum]
  exact Nat.add_le_add ((component_count _).trans hV) ((component_count _).trans hW)

theorem carrier_size {n : ℕ} (hV : Nat.card V ≤ n) (hW : Nat.card W ≤ n)
    (i : Index G H) : Nat.card (carrier i) ≤ n := by
  cases i with
  | inl c => exact (component_size c).trans hV
  | inr t => exact (component_size t).trans hW

variable (T : ComponentTable G H)

def label (i : Index G H) : Index G H :=
  ((elements (Index G H)).find? (fun j => (T i j).isSome)).getD i

theorem row_nonempty (h : TableExact T) (i : Index G H) :
    ((elements (Index G H)).find? (fun j => (T i j).isSome)).isSome = true :=
  List.find?_isSome.mpr ⟨i, mem_elements i, (h i i).mpr ⟨Iso.refl⟩⟩

theorem iso_label (h : TableExact T) (i : Index G H) : Nonempty (piece i ≃g piece (label T i)) := by
  unfold label
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (row_nonempty T h i)
  rw [hj]
  have hs := List.find?_some hj
  exact (h i j).mp hs

theorem label_eq_iff (h : TableExact T) (i j : Index G H) :
    label T i = label T j ↔ Nonempty (piece i ≃g piece j) := by
  constructor
  · intro e
    have hi := iso_label T h i
    rw [e] at hi
    obtain ⟨a⟩ := hi
    obtain ⟨b⟩ := iso_label T h j
    exact ⟨b.symm.comp a⟩
  · rintro ⟨f⟩
    have erow : (fun t => (T i t).isSome) = (fun t => (T j t).isSome) := by
      funext t
      rw [Bool.eq_iff_iff, h, h]
      exact ⟨fun ⟨a⟩ => ⟨a.comp f.symm⟩, fun ⟨a⟩ => ⟨a.comp f⟩⟩
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (row_nonempty T h j)
    rw [label, label, erow, ht]
    rfl

def leftLabel (c : G.ConnectedComponent) := label T (inl c)
def rightLabel (t : H.ConnectedComponent) := label T (inr t)

theorem balanced_table_iff (h : TableExact T) :
    Balanced (leftLabel T) (rightLabel T) ↔ Nonempty (G ≃g H) :=
  balanced_components_iff _ _ (fun c t => label_eq_iff T h (inl c) (inr t))

/-- Count only labels in the index list. In particular, no enumeration of
isomorphism types or permutations of components is needed. -/
def balanceCheck : Bool :=
  (elements (Index G H)).all fun z =>
    decide (Nat.card {c // leftLabel T c = z} = Nat.card {t // rightLabel T t = z})

theorem balanceCheck_iff : balanceCheck T = true ↔ Balanced (leftLabel T) (rightLabel T) := by
  simp [balanceCheck, Balanced]

/-- The extra table check makes the readback total even for an inconsistent table. -/
def fromTable : Option (G ≃g H) :=
  if hb : balanceCheck T = true then
    let p := pairing ((balanceCheck_iff T).mp hb)
    if hv : (elements G.ConnectedComponent).all (fun c => (T (inl c) (inr (p c))).isSome) then
      some (assemble p (fun c => (T (inl c) (inr (p c))).get (List.all_eq_true.mp hv c (mem_elements c))))
    else none
  else none

theorem fromTable_none_iff (h : TableExact T) :
    fromTable T = none ↔ ¬ Nonempty (G ≃g H) := by
  constructor
  · intro hn he
    have hb := (balanced_table_iff T h).mpr he
    have hc := (balanceCheck_iff T).mpr hb
    let p := pairing hb
    have hv : (elements G.ConnectedComponent).all (fun c => (T (inl c) (inr (p c))).isSome) := by
      apply List.all_eq_true.mpr
      intro c _
      exact (h _ _).mpr ((label_eq_iff T h _ _).mp (pairing_label hb c))
    unfold fromTable at hn
    rw [dite_eq_left hc] at hn
    change (if e : (elements G.ConnectedComponent).all
      (fun c => (T (inl c) (inr (p c))).isSome) then _ else _) = _ at hn
    rw [dite_eq_left hv] at hn
    contradiction
  · intro hn
    cases fromTable T with
    | none => rfl
    | some e => exact (hn ⟨e⟩).elim

end GI.Graph
