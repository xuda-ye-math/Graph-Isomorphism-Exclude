module

public import GIReduce.Auxiliary.SingleExponential.Operators.Paths.Network
public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Display
public import Isomorphism.SingleExponential.Auxiliary.Components.Prescribed
public import Isomorphism.SingleExponential.Auxiliary.Components.Full
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Deck
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Action
public import Isomorphism.SingleExponential.Auxiliary.Basis.Transport
public import GIMachine.First.Atom.Pointwise.Points
public import GIMachine.First.Atom.Strip.Iterate
public import GIMachine.Quartic.Affine.Principal.Bits

@[expose] public section

/-!
# Parent pointers and traces of the breadth-first search

Pure list functions mirroring the breadth-first guide of a path network.
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components

section PureBFS

variable {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (N : Network F G I C)

/-- Vertex sequence visited by a walk from source to target. -/
def walkVerts : ∀ {i j : I}, N.Walk i j → List I
  | i, _, .nil _ => [i]
  | _, k, .push a _ => walkVerts a ++ [k]

theorem walkVerts_length {i j : I} (w : N.Walk i j) :
    (walkVerts N w).length = w.length + 1 := by
  induction w with
  | nil => simp [walkVerts, Network.Walk.length]
  | push _ _ ih => simp [walkVerts, Network.Walk.length, ih]

/-- Prefix of a walk of length `r ≤ w.length`. -/
def walkPrefix : ∀ {i j : I} (w : N.Walk i j) (r : ℕ), r ≤ w.length → Σ k, N.Walk i k
  | i, _, .nil _, _, _ => ⟨i, .nil i⟩
  | _, _, .push a e, r, _ =>
    if h : r ≤ a.length then walkPrefix a r h else ⟨_, a.push e⟩

theorem walkPrefix_zero {i j : I} (w : N.Walk i j) :
    walkPrefix N w 0 (Nat.zero_le _) = ⟨i, .nil i⟩ := by
  induction w with
  | nil => simp [walkPrefix]
  | push a _ ih =>
    simp only [walkPrefix, Nat.zero_le, ↓reduceDIte]
    exact ih

theorem walkPrefix_end {i j : I} (w : N.Walk i j) :
    walkPrefix N w w.length le_rfl = ⟨j, w⟩ := by
  cases w with
  | nil => simp [walkPrefix]
  | push a e =>
    have h : ¬ (a.length + 1 ≤ a.length) := by omega
    simp [walkPrefix, Network.Walk.length, h]

theorem walkPrefix_fst {i j : I} (w : N.Walk i j) (r : ℕ) (hr : r ≤ w.length) :
    (walkPrefix N w r hr).1 = (walkVerts N w).get ⟨r, by rw [walkVerts_length]; omega⟩ := by
  induction w with
  | nil =>
    have hr0 : r = 0 := by simpa [Network.Walk.length] using hr
    subst hr0
    simp [walkPrefix, walkVerts]
  | push a e ih =>
    by_cases h : r ≤ a.length
    · simp only [walkPrefix, h, ↓reduceDIte, walkVerts, List.get_eq_getElem]
      rw [List.getElem_append_left (by rw [walkVerts_length]; omega)]
      exact ih h
    · have hreq : r = a.length + 1 := by
        simp only [Network.Walk.length] at hr
        omega
      subst hreq
      simp only [walkPrefix, h, ↓reduceDIte, walkVerts, List.get_eq_getElem]
      rw [List.getElem_append_right (by rw [walkVerts_length])]
      simp [walkVerts_length]

theorem walkPrefix_step {i j : I} (w : N.Walk i j) (r : ℕ) (hr : r < w.length) :
    ∃ e : N.adj (walkPrefix N w r hr.le).1 (walkPrefix N w (r + 1) hr).1,
      walkPrefix N w (r + 1) hr = ⟨_, (walkPrefix N w r hr.le).2.push e⟩ := by
  induction w with
  | nil => simp [Network.Walk.length] at hr
  | push a e ih =>
    by_cases h : r + 1 ≤ a.length
    · have hle : r ≤ a.length := by omega
      have hlt : r < a.length := by omega
      have h1 : walkPrefix N (a.push e) r hr.le = walkPrefix N a r hle := by
        simp [walkPrefix, hle]
      have h2 : walkPrefix N (a.push e) (r + 1) hr = walkPrefix N a (r + 1) h := by
        simp [walkPrefix, h]
      rw [h1, h2]
      exact ih hlt
    · have hreq : r = a.length := by
        simp only [Network.Walk.length] at hr
        omega
      subst hreq
      have h1 : walkPrefix N (a.push e) a.length hr.le = ⟨_, a⟩ := by
        simp only [walkPrefix, le_rfl, ↓reduceDIte]
        exact walkPrefix_end N a
      have h2 : walkPrefix N (a.push e) (a.length + 1) hr = ⟨_, a.push e⟩ := by
        have hlt : ¬ (a.length + 1 ≤ a.length) := by omega
        simp [walkPrefix, hlt]
      rw [h1, h2]
      exact ⟨e, rfl⟩

variable [DecidableEq I] [∀ i j, Decidable (N.adj i j)]

/-- Parent-pointer table mirroring `Network.layer`. -/
def bfsParent (vs : List I) : ℕ → I → I → Option I
  | 0, i, j => if i = j then some i else none
  | n + 1, i, j =>
    match bfsParent vs n i j with
    | some p => some p
    | none => vs.find? fun k => (bfsParent vs n i k).isSome && decide (N.adj k j)

/-- Single backward-trace step along `parent` toward `i`. -/
def traceStep (parent : I → Option I) (i : I) : List I → List I
  | [] => []
  | c :: cs =>
    if c = i then c :: cs
    else match parent c with
      | some p => p :: c :: cs
      | none => c :: cs

theorem layer_self (vs : List I) (n : ℕ) (i : I) :
    N.layer vs n i i = some (.nil i) := by
  induction n with
  | zero => simp [Network.layer]
  | succ n ih => simp [Network.layer, ih]

theorem layer_freeze (vs : List I) {n : ℕ} {i j : I} {w : N.Walk i j}
    (h : N.layer vs n i j = some w) : N.layer vs (n + 1) i j = some w := by
  simp [Network.layer, h]

omit [DecidableEq I] in
private theorem pick_find_agree {i : I} (j : I) {prevP : I → Option I}
    {prevW : ∀ k, Option (N.Walk i k)} (ks : List I)
    (hagree : ∀ k, (prevP k).isSome = (prevW k).isSome) :
    (ks.find? (fun k => (prevP k).isSome && decide (N.adj k j))).isSome =
      (N.pick i prevW j ks).isSome ∧
    ∀ {q : N.Walk i j}, N.pick i prevW j ks = some q →
      ∃ (k : I) (p : N.Walk i k) (e : N.adj k j),
        ks.find? (fun k => (prevP k).isSome && decide (N.adj k j)) = some k ∧
        prevW k = some p ∧ q = p.push e := by
  induction ks with
  | nil =>
    refine ⟨rfl, fun h => by cases h⟩
  | cons a ks ih =>
    unfold Network.pick
    rw [List.find?_cons]
    cases ha : prevW a with
    | none =>
      have hp : (prevP a).isSome = false := by rw [hagree, ha]; rfl
      simp only [hp, Bool.false_and]
      exact ih
    | some p =>
      have hp : (prevP a).isSome = true := by rw [hagree, ha]; rfl
      simp only [hp, Bool.true_and]
      by_cases hadj : N.adj a j
      · simp only [hadj, decide_true, ↓reduceDIte]
        refine ⟨rfl, fun hq => ?_⟩
        cases hq
        exact ⟨a, p, hadj, rfl, ha, rfl⟩
      · simp only [hadj, decide_false, ↓reduceDIte]
        exact ih

theorem bfsParent_spec (vs : List I) :
    ∀ (n : ℕ) (i j : I),
      (bfsParent N vs n i j).isSome = (N.layer vs n i j).isSome ∧
      (∀ {k : I} {p : N.Walk i k} {e : N.adj k j},
        N.layer vs n i j = some (p.push e) →
        bfsParent N vs n i j = some k ∧ N.layer vs n i k = some p)
  | 0, i, j => by
    refine ⟨?_, ?_⟩
    · by_cases h : i = j <;> simp [bfsParent, Network.layer, h]
    · intro k p e hlay
      by_cases h : i = j
      · subst h
        simp only [Network.layer, ↓reduceDIte, Option.some.injEq] at hlay
        cases hlay
      · simp [Network.layer, h] at hlay
  | n + 1, i, j => by
    have ih := bfsParent_spec vs n i
    unfold bfsParent Network.layer
    cases hlay : N.layer vs n i j with
    | some w =>
      have hp : (bfsParent N vs n i j).isSome = true := by
        rw [(ih j).1, hlay]; rfl
      obtain ⟨p₀, hp₀⟩ := Option.isSome_iff_exists.mp hp
      rw [hp₀]
      refine ⟨rfl, fun {k p e} hw => ?_⟩
      cases hw
      obtain ⟨hpar, hprev⟩ := (ih j).2 hlay
      rw [hp₀] at hpar
      exact ⟨hpar, layer_freeze N vs hprev⟩
    | none =>
      have hp : (bfsParent N vs n i j).isSome = false := by
        rw [(ih j).1, hlay]; rfl
      have hpnone : bfsParent N vs n i j = none :=
        Option.not_isSome_iff_eq_none.mp (by simp [hp])
      rw [hpnone]
      have hpf := pick_find_agree N j vs (fun k => (ih k).1)
      refine ⟨hpf.1, fun {k p e} hpick => ?_⟩
      obtain ⟨k', p', e', hfind, hprev, heq⟩ := hpf.2 hpick
      cases heq
      exact ⟨hfind, layer_freeze N vs hprev⟩

theorem traceStep_spec (vs : List I) {n : ℕ} {i j : I} {w : N.Walk i j}
    (hw : N.layer vs n i j = some w) :
    ∀ (r : ℕ), w.length ≤ r → ∀ (sfx : List I),
      (traceStep (bfsParent N vs n i) i)^[r] (j :: sfx) = walkVerts N w ++ sfx := by
  induction w with
  | nil =>
    intro r _ sfx
    induction r with
    | zero => simp [walkVerts]
    | succ r ih =>
      rw [Function.iterate_succ_apply]
      have hfix : traceStep (bfsParent N vs n i) i (i :: sfx) = i :: sfx := by
        simp [traceStep]
      rw [hfix]
      exact ih (by simp [Network.Walk.length])
  | @push k j p e ih =>
    intro r hr sfx
    have hne : j ≠ i := by
      intro heq
      subst heq
      rw [layer_self N vs n j] at hw
      cases hw
    obtain ⟨hpar, hprev⟩ := (bfsParent_spec N vs n i j).2 hw
    cases r with
    | zero => simp [Network.Walk.length] at hr
    | succ r' =>
      rw [Function.iterate_succ_apply]
      have hstep : traceStep (bfsParent N vs n i) i (j :: sfx) = k :: j :: sfx := by
        simp [traceStep, hne, hpar]
      rw [hstep]
      have hr' : p.length ≤ r' := by
        simp only [Network.Walk.length] at hr
        omega
      rw [ih hprev r' hr' (j :: sfx)]
      simp [walkVerts]

theorem traceStep_nonempty (parent : I → Option I) (i j : I) (r : ℕ) :
    ((traceStep parent i)^[r] [j]).length ≥ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    cases htr : (traceStep parent i)^[r] [j] with
    | nil => rw [htr] at ih; simp at ih
    | cons c cs =>
      dsimp only [traceStep]
      by_cases hc : c = i
      · simp [hc]
      · simp only [hc, ↓reduceIte]
        cases parent c <;> simp

theorem traceStep_length_le (parent : I → Option I) (i j : I) (r : ℕ) :
    ((traceStep parent i)^[r] [j]).length ≤ r + 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    cases htr : (traceStep parent i)^[r] [j] with
    | nil => simp [traceStep]
    | cons c cs =>
      rw [htr] at ih
      dsimp only [traceStep]
      by_cases hc : c = i
      · simp only [hc, ↓reduceIte, List.length_cons] at ih ⊢; omega
      · simp only [hc, ↓reduceIte]
        cases parent c <;> (simp only [List.length_cons] at ih ⊢; omega)

/-- The first element satisfying a test is found by `List.find?`. -/
theorem find?_get_min {α : Type*} (P : α → Bool) :
    ∀ (l : List α) (k : Fin l.length), P (l.get k) = true →
      (∀ k' : Fin l.length, k' < k → P (l.get k') = false) → l.find? P = some (l.get k)
  | [], k, _, _ => k.elim0
  | a :: l, ⟨0, _⟩, hk, _ => by
    have ha : P a = true := hk
    simp [ha]
  | a :: l, ⟨k + 1, h⟩, hk, hmin => by
    have ha : P a = false := hmin ⟨0, Nat.succ_pos _⟩ (Nat.succ_pos k)
    rw [List.find?_cons, ha]
    exact find?_get_min P l ⟨k, Nat.lt_of_succ_lt_succ h⟩ hk
      (fun k' hk' => hmin ⟨k'.val + 1, Nat.succ_lt_succ k'.isLt⟩ (Nat.succ_lt_succ hk'))

/-- Variant of `find?_get_min` with a named value at the first position. -/
theorem find?_first {α : Type*} (P : α → Bool) (l : List α) (k : Fin l.length) (b : α)
    (hb : l.get k = b) (hk : P b = true)
    (hmin : ∀ k' : Fin l.length, k' < k → P (l.get k') = false) : l.find? P = some b := by
  subst hb
  exact find?_get_min P l k hk hmin

end PureBFS

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths
