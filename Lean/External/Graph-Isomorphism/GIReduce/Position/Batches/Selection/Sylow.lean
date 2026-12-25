module

public import GIReduce.Position.Batches.Selection.Simple

@[expose] public section

/-!
# Computing one Sylow subgroup of the listed simple quotient

A generating list is accepted exactly when its regular orbit size is a
power of the least prime divisor. Conjugacy of Sylow subgroups makes
this a valid label class for every nontrivial finite perfect group.
-/

namespace GI.Position.Batches.Selection.Scan

variable {G : Type*} [Group G] [DecidableEq G] [Fintype G] (p : ℕ)

def power (s : List G) : Bool :=
  let n := (elements s).length
  (List.range (Nat.log p n + 1)).any fun i => decide (n = p^i)

variable [hp : Fact p.Prime]

theorem power_iff (s : List G) : power p s ↔ IsPGroup p (listGroup s) := by
  simp only [power,size,List.any_eq_true,decide_eq_true_eq,List.mem_range,
    IsPGroup.iff_card]
  exact ⟨fun ⟨i,_,hi⟩ => ⟨i,hi⟩,fun ⟨i,hi⟩ => ⟨i,
    Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.out.one_lt hi.ge),hi⟩⟩

variable (xs : List G) (hx : ∀ x, x ∈ xs)

def pgens := run (fun x => [x]) (power p) xs []

omit [Fact p.Prime] in
theorem pgens_length : (pgens p xs).length ≤ xs.length := by
  simpa [pgens] using length (fun x => [x]) (power p) xs [] 1 (by simp)

def pick : Sylow p G where
  toSubgroup := listGroup (pgens p xs)
  maximal_isPGroup.left := sound (fun x => [x]) (power p) (fun A => IsPGroup p A) (power_iff p) xs [] (by
    rw [show listGroup ([] : List G) = ⊥ by simp [listGroup]]
    exact IsPGroup.of_bot)
  maximal_isPGroup.right B hb hl := by
    have hg (x : G) : x ∈ listGroup [x] := Subgroup.subset_closure (List.mem_singleton.mpr rfl)
    have hm (x : G) (he : x ∈ B) : listGroup [x] ≤ B :=
      (Subgroup.closure_le _).mpr (fun _ h => (List.mem_singleton.mp h).symm ▸ he)
    have hr := maximal (fun x => [x]) (power p) (fun A => IsPGroup p A) (power_iff p)
      (fun _ _ he hp => hp.to_le he) hg B hb hm xs [] hl
    exact fun x he => hr x (hx x) he

omit [Fintype G] [DecidableEq G] in
theorem conjugate [Finite G] (P : Sylow p G) (e : MulAut G) :
    ∃ g, (P : Subgroup G).map e.toMonoidHom =
      (P : Subgroup G).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G P (e • P)
  exact ⟨g,congrArg Sylow.toSubgroup hg.symm⟩

variable [Group.IsPerfect G] [Nontrivial G]

omit [Fintype G] [DecidableEq G] in
theorem proper_sylow [Finite G] (P : Sylow p G) : (P : Subgroup G) ≠ ⊤ := by
  intro he
  have h := P.isPGroup
  rw [he] at h
  have := (h.of_equiv Subgroup.topEquiv).isNilpotent
  exact Group.IsPerfect.not_isSolvable G inferInstance

def sylowClass (hd : p ∣ Nat.card G) : Class G where
  U := (pick p xs hx : Subgroup G)
  nonzero := by
    intro he
    have h := (pick p xs hx).not_dvd_index
    rw [he,Subgroup.index_bot] at h
    exact h hd
  proper := proper_sylow p _
  stable := conjugate p _

end GI.Position.Batches.Selection.Scan
