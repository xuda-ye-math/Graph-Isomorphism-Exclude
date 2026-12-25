module

public import GIReduce.Query.Bounds

@[expose] public section

/-!
# Sequential accounting for table operations

For fixed reply data the local charges and multiplicities add along the
visited branch of a bind. A common bit bound suffices for both halves.
-/

namespace GI.Tables.Charges

variable {Q α β : Type} {A : Q → Type} {size : Q → ℕ}
    {f : ∀ q, A q} {p : Query A α} {k : α → Query A β}
    {x y n m b z : ℕ}

theorem raise (h : Query.Within size f p ⟨x, n, b⟩)
    (hx : x ≤ y) (hn : n ≤ m) (hb : b ≤ z) :
    Query.Within size f p ⟨y, m, z⟩ :=
  ⟨Nat.le_trans h.1 hx, Nat.le_trans h.2.1 hn, fun q hq => Nat.le_trans (h.2.2 q hq) hb⟩

theorem bind (h : Query.Within size f p ⟨x, n, b⟩)
    (hk : Query.Within size f (k (p.run f)) ⟨y, m, b⟩) :
    Query.Within size f (p.bind k) ⟨x + y, n + m, b⟩ := by
  rw [Query.Within, Query.localCost_bind, Query.requests_bind, List.length_append,
    List.forall_mem_append]
  exact ⟨Nat.add_le_add h.1 hk.1, Nat.add_le_add h.2.1 hk.2.1, h.2.2, hk.2.2⟩

theorem charge (z : ℕ) (h : Query.Within size f p ⟨x, n, b⟩) :
    Query.Within size f (.charge z p) ⟨z + x, n, b⟩ :=
  ⟨Nat.add_le_add_left h.1 _, h.2⟩

theorem done (a : α) : Query.Within size f (.done a) ⟨x, n, b⟩ :=
  ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h)⟩

end GI.Tables.Charges
