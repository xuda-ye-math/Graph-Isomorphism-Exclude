module

public import GIModel.Graph
public import GIModel.Vector

@[expose] public section

/-!
# Graph inputs and the measured degree

The order is part of the input. The caller may list neighbours in any order,
but each neighbour occurs once. No degree bound is supplied to the program.
-/

namespace GI

abbrev Rows (n : ℕ) := Fin n → List (Fin n)

variable {n : ℕ} {r s : Rows n} {G H : SimpleGraph (Fin n)}

def Presents (r : Rows n) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j

theorem exists_presentation (G : SimpleGraph (Fin n)) : ∃ r, Presents r G := by
  classical
  refine ⟨fun i => (G.neighborFinset i).toList, fun i => ⟨Finset.nodup_toList _, ?_⟩⟩
  intro j
  simp

theorem Presents.unique (hr : Presents r G) (hs : Presents r H) : G = H :=
  SimpleGraph.ext (funext fun i => funext fun j =>
    propext (((hr i).2 j).symm.trans ((hs i).2 j)))

theorem Presents.reorder (hr : Presents r G) (h : ∀ i, (r i).Perm (s i)) :
    Presents s G :=
  fun i => ⟨(h i).nodup_iff.mp (hr i).1,
    fun j => (h i).mem_iff.symm.trans ((hr i).2 j)⟩

theorem Presents.perm (hr : Presents r G) (hs : Presents s G) (i : Fin n) :
    (r i).Perm (s i) :=
  (List.perm_ext_iff_of_nodup (hr i).1 (hs i).1).mpr
    fun j => ((hr i).2 j).trans ((hs i).2 j).symm

theorem Presents.length (hr : Presents r G) (i : Fin n) :
    (r i).length = (G.neighborSet i).ncard := by
  classical
  have e : (r i).toFinset = G.neighborFinset i := by
    ext j
    simp [((hr i).2 j)]
  rw [← List.toFinset_card_of_nodup (hr i).1, e]
  simp

def Rows.degree (r : Rows n) : Nat := Finset.univ.sup fun i => (r i).length

theorem Presents.degree_le_iff (hr : Presents r G) (d : ℕ) :
    r.degree ≤ d ↔ DegreeBound G d := by
  simp [Rows.degree, Finset.sup_le_iff, hr.length, DegreeBound]

def actualDegree (r s : Rows n) : Nat := max r.degree s.degree

theorem actualDegree_le_iff (hr : Presents r G) (hs : Presents s H) (d : ℕ) :
    actualDegree r s ≤ d ↔ DegreeBound G d ∧ DegreeBound H d := by
  rw [actualDegree, max_le_iff, hr.degree_le_iff, hs.degree_le_iff]

def internalDegree (r s : Rows n) : Nat := max 5 (actualDegree r s)

def Codec.rows (n : Nat) : Codec (Rows n) :=
  (Codec.label n).list.vector n

def Codec.rowPair (n : Nat) : Codec (Rows n × Rows n) :=
  (Codec.rows n).pair (Codec.rows n)

def encodeInput (r s : Rows n) : Bits :=
  Codec.nat.put n ++ (Codec.rowPair n).put (r, s)

abbrev Input := Σ n, Rows n × Rows n

def decodeInput (w : Bits) : Option Input := do
  let (n, w') ← Codec.nat.read w
  let rs ← (Codec.rowPair n).decode w'
  return ⟨n, rs⟩

@[simp] theorem decode_encode (r s : Rows n) :
    decodeInput (encodeInput r s) = some ⟨n, r, s⟩ := by
  simp [decodeInput, encodeInput]

theorem decodeInput_iff {w : Bits} : decodeInput w = some ⟨n, r, s⟩ ↔
    w = encodeInput r s := by
  constructor
  · intro h
    unfold decodeInput at h
    cases q : Codec.nat.read w with
    | none => simp [q] at h
    | some z =>
      obtain ⟨m, rest⟩ := z
      cases t : (Codec.rowPair m).decode rest with
      | none => simp [q, t] at h
      | some rs =>
        rw [q] at h
        change ((Codec.rowPair m).decode rest).bind (fun v => some (⟨m, v⟩ : Input)) = _ at h
        rw [t] at h
        change some (⟨m, rs⟩ : Input) = some _ at h
        replace h := Option.some.inj h
        cases h
        rw [(Codec.nat.spec _ _ _).mp q, ((Codec.rowPair _).decode_iff).mp t]
        rfl
  · rintro rfl
    exact decode_encode _ _

def GraphEncoding (G H : SimpleGraph (Fin n)) (w : Bits) : Prop :=
  ∃ r s : Rows n, Presents r G ∧ Presents s H ∧ w = encodeInput r s

theorem exists_encoding (G H : SimpleGraph (Fin n)) : ∃ w, GraphEncoding G H w := by
  obtain ⟨r, hr⟩ := exists_presentation G
  obtain ⟨s, hs⟩ := exists_presentation H
  exact ⟨_, r, s, hr, hs, rfl⟩

theorem GraphEncoding.decode {w : Bits} (h : GraphEncoding G H w) :
    ∃ r s : Rows n, Presents r G ∧ Presents s H ∧ decodeInput w = some ⟨n, r, s⟩ := by
  obtain ⟨r, s, hr, hs, rfl⟩ := h
  exact ⟨r, s, hr, hs, decode_encode r s⟩

theorem GraphEncoding.unique {G' H' : SimpleGraph (Fin n)} {w : Bits}
    (h : GraphEncoding G H w) (h' : GraphEncoding G' H' w) : G = G' ∧ H = H' := by
  obtain ⟨r, s, hr, hs, e⟩ := h.decode
  obtain ⟨r', s', hr', hs', e'⟩ := h'.decode
  rw [e] at e'
  have hpair : (r, s) = (r', s') := by simpa using e'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  exact ⟨hr.unique hr', hs.unique hs'⟩

theorem GraphEncoding.order_eq {m : ℕ} {G' H' : SimpleGraph (Fin m)} {w : Bits}
    (h : GraphEncoding G H w) (h' : GraphEncoding G' H' w) : n = m := by
  obtain ⟨_, _, _, _, e⟩ := h.decode
  obtain ⟨_, _, _, _, f⟩ := h'.decode
  exact congrArg Sigma.fst (Option.some.inj (e.symm.trans f))

end GI
