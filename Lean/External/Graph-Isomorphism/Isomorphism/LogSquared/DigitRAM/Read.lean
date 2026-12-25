module

public import Isomorphism.LogSquared.DigitRAM.Station

@[expose] public section

/-! # Construct every lifted prime-layer point by a bounded sift -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Tables.Fixed GI.LogSquared.Cyclic GI.FiniteAlgebra.Transport
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace Station
variable (s : Station)

structure Read (Γ : Formula.Context α) (q : α → Station) : Prop where
  degree : Num Γ (fun i => (q i).J.degree)
  blocks : Num Γ (fun i => (q i).t.q)
  rels : PermList Γ (fun i =>
    ((q i).J.relations ((q i).m * (q i).p)).map (q i).J.cover.group.subtype)
  roots : PermList Γ (fun i =>
    (Basis.roots (q i).J (q i).m (q i).p).map (Basis.perm (q i).J (q i).m))

theorem read (q : α → Station) (a : ShortRead.Packet Γ (fun i => (q i).t.packet))
    (hm : Num Γ (fun i => (q i).m)) (hp : Num Γ (fun i => (q i).p)) : Read Γ q := by
  have r := QuarticProjection.Wide.relations (J := fun i => (q i).J)
    a.degree a.lifts a.rels (hm.mul hp)
  exact ⟨a.degree,a.blocks,r,Basis.enumerate (T := fun i => (q i).J)
    a.degree r hm hp (fun i => (q i).prime) a.lifts⟩

namespace Read
variable {q : α → Station} (h : Read Γ q)
include h


theorem pull {β : Type} {Δ : Formula.Context β} (e : β → α) (inc : Inclusion Γ Δ e) :
    Read Δ (fun i => q (e i)) :=
  ⟨h.degree.weaken inc,h.blocks.weaken inc,Word.pull h.rels e inc.port inc.value,
    Word.pull h.roots e inc.port inc.value⟩

theorem liftFin (n : α → ℕ) :
    Read (Γ.bindFin n) (fun i => q i.1) := h.pull Sigma.fst ⟨some,fun _ _ => rfl⟩

theorem size : Num Γ (fun i => (q i).width) :=
  h.roots.count.congr (fun _ => (List.length_map _).trans (Basis.length _ _ _))

theorem dim : Num Γ (fun i => (q i).dim) := h.blocks.mul h.size

theorem root (x : ∀ i, Fin (q i).width) (hx : Num Γ (fun i => (x i).val)) :
    Scan.Table Γ (fun i => (q i).J.cover.group.subtype ((q i).get (x i))) := by
  exact Atom.Probe.get (l := fun i => Basis.roots (q i).J (q i).m (q i).p)
    (f := fun i => ⇑(Basis.perm (q i).J (q i).m)) h.roots h.degree
    (i := fun i => (x i).cast (Basis.length _ _ _).symm) hx

theorem index (g : ∀ i, (q i).J.cover.group)
    (hg : Scan.Table Γ (fun i => (q i).J.cover.group.subtype (g i)))
    (j : ∀ i, Fin (q i).width)
    (e : ∀ i x, (q i).π (g i) = (q i).π ((q i).get x) ↔ x = j i) :
    Num Γ (fun i => (j i).val) := by
  let n := fun i => (q i).width
  let t := (h.liftFin n).root Sigma.snd (Num.finIndex Γ n)
  have b := (h.rels.liftFin n).member
    ((hg.liftFin n).mul (t.inv (h.degree.liftFin n)) (h.degree.liftFin n)) (h.degree.liftFin n)
  refine firstFin (p := fun i x => x = j i) h.size ?_ j (fun _ => rfl)
    (fun i x lt he => lt.ne (congrArg Fin.val he))
  apply b.congr
  intro z
  exact congrArg bit (propext ((Basis.same (q z.1).J (q z.1).m (q z.1).p _ _).trans (e _ _)))

end Read

end Station

end GI.LogSquared.DigitRAM
end
