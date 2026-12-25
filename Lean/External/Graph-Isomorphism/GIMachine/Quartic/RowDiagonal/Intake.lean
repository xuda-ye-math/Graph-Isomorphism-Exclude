module

public import GIReduce.Bound.Ordinary.Linked.Packet
public import GIMachine.First.Image.Conditional
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# A visible linked input with two separate domains

The original generators carry columns for the cover, the quotient and
the points. The chosen quotient generators carry both their own action
and the row action. The incidence matrix is stored in row order.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image GI.Faithful GI.Faithful.Linked

section One

variable {d m s k n : ℕ} {G Q : Type} [Group G] [Group Q] (t : Input d m s k n G Q)

def incidenceBits := (List.ofFn fun i => List.ofFn (t.incidence i)).flatten

def input :=
  Codec.nat.put t.width ++ (Codec.nat.put d ++ (Codec.nat.put m ++
  (Codec.nat.put s ++ (Codec.nat.put k ++ (Codec.nat.put n ++
    Labels.pair ((Codec.permutation m).list.put (t.generators.map t.cover))
    (Labels.pair ((Codec.permutation s).list.put
      (t.generators.map (t.numbered.action.comp t.S.top)))
    (Labels.pair ((Codec.permutation s).list.put (t.numbered.gens.map t.numbered.action))
    (Labels.pair ((Codec.permutation k).list.put (t.numbered.gens.map t.S.rows.toPerm))
    (Labels.pair ((Codec.permutation n).list.put (t.generators.map t.S.points.toPerm))
    (Labels.pair (List.ofFn t.source)
    (Labels.pair (List.ofFn t.target) (incidenceBits t))))))))))))

theorem width_le : t.width ≤ 16 + (input t).length := by
  rw [input,List.length_append,Codec.nat_length]
  omega

end One

variable {α : Type} {Γ : Formula.Context α} {d m s k n : α → ℕ}
    {G Q : α → Type} [∀ a, Group (G a)] [∀ a, Group (Q a)]
    {t : ∀ a, Input (d a) (m a) (s a) (k a) (n a) (G a) (Q a)}

structure Data (Γ : Formula.Context α)
    (t : ∀ a, Input (d a) (m a) (s a) (k a) (n a) (G a) (Q a)) : Prop where
  parameter : Num Γ d
  degree : Num Γ m
  topDegree : Num Γ s
  rowCount : Num Γ k
  pointCount : Num Γ n
  cover : PermList Γ (fun a => (t a).generators.map (t a).cover)
  top : PermList Γ (fun a => (t a).generators.map ((t a).numbered.action.comp (t a).S.top))
  numbered : PermList Γ (fun a => (t a).numbered.gens.map (t a).numbered.action)
  rows : PermList Γ (fun a => (t a).numbered.gens.map (t a).S.rows.toPerm)
  points : PermList Γ (fun a => (t a).generators.map (t a).S.points.toPerm)
  source : Word Γ (fun a => List.ofFn (t a).source)
  target : Word Γ (fun a => List.ofFn (t a).target)
  incidence : Word Γ (fun a => incidenceBits (t a))

namespace Data

private theorem maximum {u v : α → ℕ} (hu : Num Γ u) (hv : Num Γ v) :
    Num Γ (fun a => max (u a) (v a)) := by
  apply (hu.iteLe hv hv hu).congr
  intro a
  split
  · exact (max_eq_right ‹_›).symm
  exact (max_eq_left (le_of_not_ge ‹_›)).symm

variable (h : Data Γ t)
include h

theorem width : Num Γ (fun a => (t a).width) := by
  have hg : Num Γ (fun a => (t a).generators.length) :=
    h.cover.count.congr (fun _ => List.length_map _)
  have hq : Num Γ (fun a => (t a).numbered.gens.length) :=
    h.numbered.count.congr (fun _ => List.length_map _)
  let one := Num.const Γ 1
  exact maximum (Num.const Γ 16) (maximum (h.degree.add one)
    (maximum (h.topDegree.add one) (maximum (h.rowCount.add one)
    (maximum (h.pointCount.add one) (maximum hg hq)))))

theorem word : Word Γ (fun a => input (t a)) :=
  h.width.put.append (h.parameter.put.append (h.degree.put.append
    (h.topDegree.put.append (h.rowCount.put.append (h.pointCount.put.append
      (Labels.writePair h.cover (Labels.writePair h.top (Labels.writePair h.numbered
        (Labels.writePair h.rows (Labels.writePair h.points (Labels.writePair h.source
          (Labels.writePair h.target h.incidence))))))))))))

theorem pull {β : Type} {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ k i, Δ.val (r k) i = Γ.val k (e i)) :
    Data Δ (fun i => t (e i)) :=
  ⟨h.parameter.pull e r hr,h.degree.pull e r hr,h.topDegree.pull e r hr,
    h.rowCount.pull e r hr,h.pointCount.pull e r hr,
    Word.pull h.cover e r hr,Word.pull h.top e r hr,Word.pull h.numbered e r hr,
    Word.pull h.rows e r hr,Word.pull h.points e r hr,
    h.source.pull e r hr,h.target.pull e r hr,h.incidence.pull e r hr⟩

theorem reindex {β : Type} (e : β → α) : Data (Γ.reindex e) (fun i => t (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (l : α → ℕ) : Data (Γ.bindFin l) (fun i => t i.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

omit h in
theorem read (hw : Word Γ (fun a => input (t a))) : Data Γ t := by
  unfold input at hw
  obtain ⟨_,h₀⟩ := Labels.readNat hw
  obtain ⟨hd,h₁⟩ := Labels.readNat h₀
  obtain ⟨hm,h₂⟩ := Labels.readNat h₁
  obtain ⟨hs,h₃⟩ := Labels.readNat h₂
  obtain ⟨hk,h₄⟩ := Labels.readNat h₃
  obtain ⟨hn,h₅⟩ := Labels.readNat h₄
  obtain ⟨hg,h₆⟩ := Labels.readPair h₅
  obtain ⟨ht,h₇⟩ := Labels.readPair h₆
  obtain ⟨hq,h₈⟩ := Labels.readPair h₇
  obtain ⟨hr,h₉⟩ := Labels.readPair h₈
  obtain ⟨hp,h₁₀⟩ := Labels.readPair h₉
  obtain ⟨ha,h₁₁⟩ := Labels.readPair h₁₀
  obtain ⟨hb,hi⟩ := Labels.readPair h₁₁
  exact ⟨hd,hm,hs,hk,hn,hg,ht,hq,hr,hp,ha,hb,hi⟩

end Data
end GI.RAM.Quartic.Focus
