module

public import GIReduce.Bound.Ordinary.Linked.Entries

@[expose] public section

/-!
# Executable recovery of independent matching cosets

The successful top representative selects a nonempty entry in
each row. Its homogeneous list yields the correct supported
stabilizer by two sifts. The common hidden kernel is added even
if there are no rows. Shortening takes place in the original cover.
-/

namespace GI.Faithful.Linked.Input

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (t : Input d m s k n G Q)
    (M : Fin k → Fin k → Answer G)

def localList (q : Q) (i : Fin k) :=
  match M i (t.S.rows.act i q) with
  | none => []
  | some u => t.fix (t.other i) u.generators

def kernel (q : Q) := t.hidden ++ (List.finRange k).flatMap (t.localList M q)

theorem local_eq (hg : t.GoodEntries M) (q : Q) (hq : q ∈ Matches t.S.rows t.matrix) (i : Fin k) :
    listGroup (t.localList M q i) = t.S.localSource t.source i ⊓ t.S.supported i := by
  have h := hg i (t.S.rows.act i q)
  unfold localList
  split
  · rename_i he
    rw [he] at h
    obtain ⟨g,he',_⟩ := hq i
    have hn : g ∈ values (none : Answer G) := h.ge he'
    contradiction
  · rename_i u he
    rw [he] at h
    rw [t.fix_eq _ _ (t.mem_other i), t.S.entry_group t.source t.target (z := u) h]

theorem kernel_list (hi : t.S.Independent) (hg : t.GoodEntries M)
    (q : Q) (hq : q ∈ Matches t.S.rows t.matrix) :
    listGroup (t.kernel M q) = t.S.source t.source ⊓ t.S.top.ker :=
  t.S.kernel_list t.source _ (List.nodup_finRange _) List.mem_finRange
    hi _ t.hidden_eq _ (t.local_eq M hg q hq)

def clip (s : ℕ) (z : Answer Q) : Answer Q :=
  z.map fun a => ⟨a.generators.take (s^2),a.rep⟩

omit [Group Q] in
theorem clip_eq (z : Answer Q) (hz : Tables.Compact s z) : clip s z = z := by
  cases z with
  | none => rfl
  | some u => simp only [clip,Option.map_some,List.take_of_length_le (hz u rfl)]

def restore (z : Answer Q) : Answer G :=
  Tables.shrink t.coverNumbered
    ((clip s z).map (t.S.restore (t.operations M) (List.finRange k) (t.kernel M)))

theorem restore_compact (z : Answer Q) : Tables.Compact m (t.restore M z) :=
  Tables.shrink_compact _ _

theorem restore_exact (hi : t.S.Independent) (hg : t.GoodEntries M)
    (h : t.passes M = true) (z : Answer Q) (hz : (t.table M h).Good s z) :
    values (t.restore M z) = t.solutions := by
  have ht : values z = Matches t.S.rows t.matrix := hz.1.trans (t.table_exact M h hg)
  rw [values,restore,Tables.shrink_exact,clip_eq z hz.2]
  cases z with
  | none => exact (t.S.empty ht.symm).symm
  | some u =>
    have he : u.solutions = Matches t.S.rows t.matrix := ht
    have hq := System.rep_mem he
    exact (t.operations_correct M hi hg).restore_exact _ _
      (List.nodup_finRange _) List.mem_finRange he (t.kernel_list M hi hg u.rep hq)

end GI.Faithful.Linked.Input
