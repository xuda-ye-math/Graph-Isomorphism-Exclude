module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Columns

@[expose] public section

/-!
# Forming a packet from the generator action or the full evaluation service
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Mail

open Formula Image GI.RAM.Quartic GI.Faithful
open Mixed.Prime (Job)
open Mixed.Replay (wrap receipts)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

theorem coefficientWord (g : Generators Γ x) : Word Γ (fun i => coefficients (x i)) := by
  let m := fun i => (x i).N.m
  let n := fun z : Σ i, Fin (m i) => (x z.1).N.n
  apply Archive.array (n := m) (xs := fun i => coefficient (x i)) (f := id) g.m
  exact write (Γ := Γ.bindFin m) (x := x ∘ Sigma.fst)
    (fun z => (x z.1).coefficient z.2) (g.n.liftFin m)
    (g.coeffAt (Δ := (Γ.bindFin m).bindFin n) (fun z => z.1.1) (fun j => some (some j))
      (fun _ _ => rfl) (fun z => z.1.2) Sigma.snd ((Num.finIndex Γ m).liftFin n)
      (Num.finIndex (Γ.bindFin m) n))

theorem packet_of_generators (gen : Generators Γ x)
    (display : Mixed.Cover.Feed Γ (fun i => (x i).a))
    (exposed : EqualizerRAM.Exposed Γ (fun i => (x i).N.R) (fun i => (x i).B.v))
    (ambient : PermList Γ (fun i => (x i).N.R.ambient.map (x i).amb))
    (colors : Mixed.Cover.Colors Γ (fun i => (x i).a)) :
    Word Γ (fun i => packet (x i)) := by
  have count := Atom.Probe.count (f := fun i => (x i).amb)
    (l := fun i => (x i).N.R.ambient) ambient
  have ha := Archive.visible (f := fun i => matrix (x i)) (l := fun i => (x i).N.R.ambient)
    count gen.actions
  exact packet_iff.mpr ⟨gen.prime,gen.n,gen.m,display.count,exposed.width,
    display.actual,ambient,exposed.marks,colors,gen.source,gen.target,coefficientWord gen,ha⟩

theorem actions_of_visible (h : Prime.Visible Γ x) :
    Word (Γ.bindFin fun i => (x i).N.R.ambient.length)
      (fun z => matrix (x z.1) ((x z.1).N.R.ambient.get z.2)) := by
  let l := fun i => (x i).N.R.ambient
  let k := fun i => (l i).length
  let n := fun z : Σ i, Fin (k i) => (x z.1).N.n
  have g := Atom.Probe.entries (f := fun i => (x i).amb) (l := l) h.ambient h.total
  apply basisMatrix (Γ := Γ.bindFin k) (x := x ∘ Sigma.fst)
    (fun z => (l z.1).get z.2) (h.seen.n.liftFin k)
  exact h.seen.actionAt (Δ := (Γ.bindFin k).bindFin n) (fun z => z.1.1)
    (fun j => some (some j)) (fun _ _ => rfl)
    (fun z => (l z.1.1).get z.1.2) Sigma.snd (g.liftFin n) (Num.finIndex _ _)

theorem generators_of_visible (h : Prime.Visible Γ x) : Generators Γ x :=
  ⟨h.seen.prime,h.seen.n,h.seen.m,h.seen.source,h.seen.target,
    fun e k he => h.seen.coeffAt e k he,actions_of_visible h⟩

theorem packet_of_visible (h : Prime.Visible Γ x) :
    Word Γ (fun i => packet (x i)) :=
  packet_of_generators (generators_of_visible h) h.display.toFeed h.exposed h.ambient h.colors

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Mail
