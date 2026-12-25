module

public import GIMachine.Quartic.Affine.Height.Controls.Inner

@[expose] public section

/-!
# Extending a projection across a normal inclusion

The candidate image of each ambient generator is the inner witness
computed on the normal subgroup. A failed witness yields no projection.
On success the original target numbering is unchanged.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Controls

open Formula Image GI.Height.Compute

section Fields

variable {G : Type} [Group G] {F : Subgroup G} [F.Normal] {n : ℕ}
    (y : Projection F n) (t : List F) (ht : listGroup t = ⊤)
    (s : List G) (hs : listGroup s = ⊤)

def imageRow (g : G) :=
  (target y).act ((inner y.p (Extension.twist y.p g) t y.domain).getD 1)

theorem extensionCount :
    bit (Extension.works y.p y.domain t s = true) = (y.extend t ht s hs).toList.length := by
  rw [Projection.extend]
  split
  · exact bit_true ‹_›
  · exact bit_false ‹_›

private theorem value {A : Type} (o : Option A) (a : A) (h : o.isSome) :
    o.getD a = o.get h := by
  cases o with
  | none => cases h
  | some _ => rfl

theorem extensionFields (z : Projection G n) (hz : y.extend t ht s hs = some z) :
    (target y).n = (target z).n ∧
    (Codec.permutation (target y).n).list.put (s.map (imageRow y t)) =
      (Codec.permutation (target z).n).list.put (s.map (action z)) := by
  unfold Projection.extend at hz
  split at hz
  · rename_i hw
    cases hz
    refine ⟨rfl,?_⟩
    apply congrArg (Codec.permutation (target y).n).list.put
    apply List.map_congr_left
    intro g _
    let he := (Extension.works_iff y.p y.onto y.domain t ht s hs).mp hw
    change (target y).act _ = (target y).act (Extension.image (T := y.T) y.p y.onto y.domain t ht he g)
    have h := Extension.accepted y.p y.onto y.domain t ht he g
    have hv := value (inner y.p (Extension.twist y.p g) t y.domain) 1 h
    exact congrArg (target y).act hv
  contradiction

end Fields

variable {α : Type} {Γ : Context α} (v : α → Atom.View)
    (F : ∀ a, Subgroup (v a).G) [∀ a, (F a).Normal]
    (t : ∀ a, List (F a)) (ht : ∀ a, listGroup (t a) = ⊤)
    (y : ∀ a, MapAt ((v a).restrict (F a))) (hn : Num Γ (fun a => (v a).n))
    (hsrc : Shown Γ (fun a => (v a).restrict (F a)) t)
    (hy : Known Γ (fun a => (v a).restrict (F a)) t y)
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤) (hgen : Shown Γ v s)

include ht hn hsrc hy hgen

theorem works :
    Num Γ (fun a => bit (Extension.works (y a).p (y a).domain (t a) (s a) = true)) := by
  let k := fun a => (s a).length
  refine allRows s (fun a g => (inner (y a).p (Extension.twist (y a).p g)
    (t a) (y a).domain).isSome) (Atom.Probe.length v s hgen) ?_
  exact innerBit (Γ := Γ.bindFin k) (fun z => v z.1) (fun z => F z.1)
    (fun z => t z.1) (fun z => ht z.1) (fun z => y z.1) (hn.liftFin k) (hsrc.liftFin k)
    (hy.liftFin k) (fun z => (s z.1).get z.2) (Atom.Probe.read v s hn hgen)

theorem images :
    PermList Γ (fun a => (s a).map (imageRow (y a) (t a))) := by
  let k := fun a => (s a).length
  refine Atom.Probe.mapTables (l := s) (fun a => imageRow (y a) (t a))
    (Atom.Probe.length v s hgen) ?_
  exact innerValue (Γ := Γ.bindFin k) (fun z => v z.1) (fun z => F z.1)
    (fun z => t z.1) (fun z => ht z.1) (fun z => y z.1) (hn.liftFin k) (hsrc.liftFin k)
    (hy.liftFin k) (fun z => (s z.1).get z.2) (Atom.Probe.read v s hn hgen)

theorem extend :
    Visible Γ v s (fun a => ((y a).extend (t a) (ht a) (s a) (hs a)).toList) := by
  let l := fun a => ((y a).extend (t a) (ht a) (s a) (hs a)).toList
  let k := fun a => (l a).length
  have fields := fun z : Σ a, Fin (k a) =>
    extensionFields (y z.1) (t z.1) (ht z.1) (s z.1) (hs z.1) ((l z.1).get z.2)
      (Option.mem_toList.mp (List.get_mem (l z.1) z.2))
  refine ⟨(works v F t ht y hn hsrc hy s hgen).congr (fun a =>
    extensionCount (y a) (t a) (ht a) (s a) (hs a)), ?_⟩
  exact ⟨(hy.degree.liftFin k).congr (fun z => (fields z).1),
    Word.congr ((images v F t ht y hn hsrc hy s hgen).liftFin k) (fun z => (fields z).2)⟩

end GI.RAM.First.Quartic.Inflation.Affine.Height.Controls
