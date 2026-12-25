module

public import GIMachine.Encoding.Write
public import GIModel.Action

@[expose] public section

/-!
# Applying one or two permutation records to a point

Each record may be followed by an arbitrary suffix. All reads pay for
the full size of the source register. Composition applies the first
record and then the second record.
-/

namespace GI.RAM

variable {n : Nat} {s : State}

theorem access_head {i : Nat} (hi5 : i ≠ 5) (hi6 : i ≠ 6)
    (σ : Equiv.Perm (Fin n)) (x : Fin n) (tail : Bits)
    (hi : s.reg i = (Codec.permutation n).put σ ++ tail)
    (hj : s.reg 3 = ones (x.val + 1)) (hk : s.reg 5 = []) (hl : s.reg 6 = []) :
    ∃ t, Executes (access i 3 5 6) s (s.set 3 (ones ((σ x).val + 1))) t ∧
      t ≤ 19 * (s.reg i).length + 11 := by
  obtain ⟨xs, rest, hxs, e⟩ := perm_at σ x
  rw [e, List.append_assoc, List.append_assoc] at hi
  exact access_exec s hi5 hi6 (by decide) (by decide) xs _ _ hi (by rw [hxs, hj]) hk hl

theorem computes_at {i : Nat} (hi : i = 0 ∨ 7 ≤ i) (σ : Equiv.Perm (Fin n)) (tail : Bits)
    (reg : s.reg i = (Codec.permutation n).put σ ++ tail) (e5 : s.reg 5 = []) (e6 : s.reg 6 = []) :
    ComputesEntry s (access i 3 5 6) σ (19 * (s.reg i).length + 11) := by
  intro t ht _ x hx
  have eq := ht i (by omega)
  rw [← eq]
  exact access_head (by omega) (by omega) σ x tail (eq.trans reg) hx
    ((ht 5 (by decide)).trans e5) ((ht 6 (by decide)).trans e6)

theorem ComputesEntry.trans {p q : Program} {a b : Nat} {σ τ : Equiv.Perm (Fin n)}
    (hp : ComputesEntry s p σ a) (hq : ComputesEntry s q τ b) :
    ComputesEntry s (.seq p q) (σ.trans τ) (1 + a + b) := by
  intro t ht h4 x hx
  obtain ⟨u, ep, hu⟩ := hp t ht h4 x hx
  obtain ⟨v, eq, hv⟩ := hq _ (ht.set (j := 3) (by decide) (by decide)
    (ones ((σ x).val + 1))) (by simp [h4]) (σ x) (State.set_here ..)
  have h := ep.seq eq
  rw [State.set_set] at h
  exact ⟨_, h, by omega⟩

theorem computes_right_action {G : Type} [Group G] (ρ : RightAction G (Fin n))
    {p q : Program} {a b : Nat} (g h : G)
    (hp : ComputesEntry s p (ρ.actEquiv g) a)
    (hq : ComputesEntry s q (ρ.actEquiv h) b) :
    ComputesEntry s (.seq p q) (ρ.actEquiv (g*h)) (1 + a + b) := by
  rw [ρ.actEquiv_mul]
  exact hp.trans hq

end GI.RAM
