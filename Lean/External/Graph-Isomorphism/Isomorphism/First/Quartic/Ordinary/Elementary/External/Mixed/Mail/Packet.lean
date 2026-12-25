module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Costs
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Array

@[expose] public section

/-!
# A finite packet for a prime-field mixed job

The action is stored only on ambient generators. The scalar and coefficient
matrices retain the input basis order. The bounds used for unary powers are
recovered from the common recursion parameters and are absent from the wire.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Mail

open Formula Image GI.RAM.Quartic GI.Faithful
open Mixed.Prime (Job)
open Mixed.Replay (wrap receipts)

def Genuine (t : Job) : Prop :=
  ∀ g h y, t.N.D.action.act (g*h) y = t.N.D.action.act h (t.N.D.action.act g y)

def matrix (t : Job) (g : t.N.A.ambient) :=
  t.rows (t.r.gens.map (t.N.D.action.act g))

def coefficient (t : Job) (j : Fin t.N.m) :=
  t.rows ((List.finRange t.N.n).map (t.coefficient j))

def coefficients (t : Job) := receipts ((List.ofFn (coefficient t)).map id)
def actions (t : Job) := receipts ((t.N.R.ambient.map (matrix t)).map id)

def pair (u v : Bits) := wrap u ++ v

local infixr:64 " ◇ " => pair

def header (t : Job) :=
  Codec.nat.put t.B.p ◇ Codec.nat.put t.N.n ◇ Codec.nat.put t.N.m ◇
    Codec.nat.put t.N.degree ◇ Codec.nat.put t.B.b

def groups (t : Job) :=
  (Codec.permutation t.a.width).list.put (t.N.R.actual.map t.act) ◇
    (Codec.permutation t.a.width).list.put (t.N.R.ambient.map t.amb) ◇
    EqualizerRAM.anchors t.N.R t.B.v ◇
    (Mixed.Cover.board t.a).code (Mixed.Cover.letters t.a) ◇
    receipts ((Mixed.Cover.fibers t.a).map id)

def vectors (t : Job) :=
  t.row t.N.x ◇ t.row t.N.y ◇ coefficients t ◇ actions t

def packet (t : Job) := header t ◇ groups t ◇ vectors t

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

structure Generators (Γ : Context α) (x : α → Job) : Prop where
  prime : Num Γ (fun i => (x i).B.p)
  n : Num Γ (fun i => (x i).N.n)
  m : Num Γ (fun i => (x i).N.m)
  source : Word Γ (fun i => (x i).row (x i).N.x)
  target : Word Γ (fun i => (x i).row (x i).N.y)
  coeffAt : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
    (∀ j i, Δ.val (k j) i = Γ.val j (e i)) →
    ∀ (r : ∀ i, Fin (x (e i)).N.m) (s : ∀ i, Fin (x (e i)).N.n),
      Num Δ (fun i => (r i).val) → Num Δ (fun i => (s i).val) →
        Word Δ (fun i => (x (e i)).row ((x (e i)).coefficient (r i) (s i)))
  actions : Word (Γ.bindFin fun i => (x i).N.R.ambient.length)
    (fun z => matrix (x z.1) ((x z.1).N.R.ambient.get z.2))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Mail
