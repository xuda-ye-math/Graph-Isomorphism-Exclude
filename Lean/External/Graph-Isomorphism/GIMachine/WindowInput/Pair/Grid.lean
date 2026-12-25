module

public import GIMachine.WindowInput.Pair.Loop

@[expose] public section

/-!
# Generating a square of words

Register twenty-five stores the degree. The outer and inner counters are
eight and two. A single cell program suffices for all coordinates.
-/

namespace GI.RAM.WindowInput.Pair

variable {n : ℕ}

def fill (k : ℕ) (p : Program) := Program.seq (copy 25 k 5) (sweep k p)

def fee (n c : ℕ) := 13*n+5+(c+3)*n

theorem fill_run (f : Fin n → Bits) (k : ℕ) (p : Program) (c : ℕ) (ok : State → Prop)
    (hk : 1 ≠ k) (hk' : 25 ≠ k) (hk'' : k ≠ 5)
    (keep : ∀ s, ok s → ∀ w v, ok ((s.set 1 w).set k v))
    (body : ∀ s, ok s → ∀ i : Fin n, s.reg k = ones (i.val+1) →
      RunsTo p s (s.set 1 (f i ++ s.reg 1)) c)
    (s : State) (hs : ok s) (hc : s.reg k = []) (hd : s.reg 25 = ones n)
    (h₅ : s.reg 5 = []) :
    RunsTo (fill k p) s (s.set 1 ((List.ofFn f).flatten ++ s.reg 1)) (fee n c) := by
  have hp := copy_exec s hk' (show 25 ≠ 5 by decide) hk'' h₅
  rw [hd,hc,List.append_nil,ones_length] at hp
  have hi := keep s hs (s.reg 1) (ones n)
  rw [State.set_id] at hi
  have he := hp.within.seq (sweep_run f k p c ok hk keep body n le_rfl _ hi
    (State.set_here ..))
  rw [State.set_set,State.set_eq _ hc,State.set_other _ hk] at he
  exact he.mono (by unfold fee; omega)

def preserved (base s : State) := ∀ i, 3 ≤ i → i ≠ 8 → s.reg i = base.reg i

theorem preserved.refl (s : State) : preserved s s := fun _ _ _ => rfl

def Cell (s : State) (p : Program) (f : Fin n → Fin n → Bits) (c : ℕ) :=
  ∀ t, preserved s t → ∀ i j : Fin n, t.reg 8 = ones (i.val+1) →
    t.reg 2 = ones (j.val+1) → RunsTo p t (t.set 1 (f i j ++ t.reg 1)) c

def grid (p : Program) := fill 8 (fill 2 p)

def gridBits (f : Fin n → Fin n → Bits) :=
  (List.ofFn fun i => (List.ofFn (f i)).flatten).flatten

variable {p : Program} {f : Fin n → Fin n → Bits} {c : ℕ} {s : State}

theorem row_run (op : Cell s p f c) (t : State) (ht : preserved s t)
    (i : Fin n) (hi : t.reg 8 = ones (i.val+1)) (hc : t.reg 2 = [])
    (hd : s.reg 25 = ones n) (h₅ : s.reg 5 = []) :
    RunsTo (fill 2 p) t (t.set 1 ((List.ofFn (f i)).flatten ++ t.reg 1)) (fee n c) := by
  refine fill_run (f i) 2 p c (fun u => preserved s u ∧ u.reg 8 = ones (i.val+1))
    (by decide) (by decide) (by decide) ?_ ?_ t ⟨ht,hi⟩ hc
    ((ht 25 (by decide) (by decide)).trans hd) ((ht 5 (by decide) (by decide)).trans h₅)
  · intro u hu w v
    refine ⟨fun l hl hl' => ?_,by simp [hu.2]⟩
    rw [State.set_other _ (show l ≠ 2 by omega),State.set_other _ (show l ≠ 1 by omega)]
    exact hu.1 l hl hl'
  · exact fun u hu j hj => op u hu.1 i j hu.2 hj

theorem grid_run (op : Cell s p f c) (hd : s.reg 25 = ones n) (h₅ : s.reg 5 = [])
    (h₂ : s.reg 2 = []) (h₈ : s.reg 8 = []) :
    RunsTo (grid p) s (s.set 1 (gridBits f ++ s.reg 1)) (fee n (fee n c)) := by
  refine fill_run (fun i => (List.ofFn (f i)).flatten) 8 (fill 2 p) (fee n c)
    (fun t => preserved s t ∧ t.reg 2 = []) (by decide) (by decide) (by decide) ?_ ?_
    s ⟨preserved.refl _,h₂⟩ h₈ hd h₅
  · intro u hu w v
    refine ⟨fun l hl hl' => ?_,by simp [hu.2]⟩
    rw [State.set_other _ hl',State.set_other _ (show l ≠ 1 by omega)]
    exact hu.1 l hl hl'
  · exact fun t ht i hi => row_run op t ht.1 i hi ht.2 hd h₅

end GI.RAM.WindowInput.Pair
