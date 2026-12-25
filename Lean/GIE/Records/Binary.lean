module

public import GIE.Records.Encode
public import GIE.Subsets.Input

@[expose] public section

/-! # Weighted rows with unrestricted tags and binary counts -/

noncomputable section
namespace GIE.Records

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv

open Weighted GI.RAM.First.Quartic.Inflation

structure Rows where
  v : ℕ
  t : ℕ
  u : ℕ
  G : Type
  [group : Group G]
  [decide : DecidableEq G]
  D : Acting G v t
  ρ : G →* Perm (Fin u)
  X : List (Row u)
  Y : List (Row u)

attribute [instance] Rows.group Rows.decide

namespace Rows

variable (q : Rows)

def input :=
  Codec.nat.put q.t ++ (Codec.nat.put q.v ++ (Codec.nat.put q.u ++
    pair ((Codec.permutation q.v).list.put (q.D.gens.map q.D.embedding))
    (pair ((Codec.permutation q.u).list.put (q.D.gens.map q.ρ))
    (pair (records (word roster) q.X) (records (word roster) q.Y)))))

def solutions := {g | carries q.X q.Y (push (q.ρ g)⁻¹)}

def colors := labels q.X ++ labels q.Y

def request : Subsets.Request where
  v := q.v
  t := q.t
  u := q.u + q.colors.length
  G := q.G
  D := q.D
  ρ := parallel q.ρ (1 : q.G →* Perm (Fin q.colors.length))
  A := coded q.colors q.X
  B := coded q.colors q.Y

theorem correct : q.request.solutions = q.solutions := by
  apply Set.ext
  intro g
  exact pack_equiv q.colors q.X q.Y (q.ρ g) (List.subset_append_left ..) (List.subset_append_right ..)

def solve (S : CoprimeSolver) : Fiber q.solutions (q.v*q.v) :=
  (q.request.solve S).ofEq q.correct

def output (S : CoprimeSolver) := Solvable.reply q.D.embedding (q.solve S).answer

variable {α : Type} {Γ : Context α} {x : α → Rows}

structure Visible (Γ : Context α) (x : α → Rows) : Prop where
  group : Present Γ (fun i => (x i).D)
  size : Num Γ (fun i => (x i).u)
  positions : PermList Γ (fun i => (x i).D.gens.map (x i).ρ)
  left : Given Γ (fun i => (x i).X)
  right : Given Γ (fun i => (x i).Y)

theorem visible (w : Word Γ (fun i => (x i).input)) : Visible Γ x := by
  obtain ⟨ht,y⟩ := readNat w
  obtain ⟨hv,y⟩ := readNat y
  obtain ⟨hu,y⟩ := readNat y
  obtain ⟨hd,y⟩ := readPair y
  obtain ⟨hp,y⟩ := readPair y
  obtain ⟨ha,hb⟩ := readPair y
  exact ⟨⟨ht,hv,hd⟩,hu,hp,ha,hb⟩

theorem Visible.write (h : Visible Γ x) : Word Γ (fun i => (x i).input) :=
  h.group.param.put.append (h.group.degree.put.append (h.size.put.append
    (writePair h.group.perms (writePair h.positions (writePair h.left h.right)))))

theorem Visible.ask (h : Visible Γ x) : Word Γ (fun i => (x i).request.input) := by
  let n i := (x i).D.gens.length
  have c : Tags Γ (fun i => (x i).colors) := union_tags h.left h.right
  have p := mapped_entry (fun i => (x i).D.gens) (fun i => (x i).ρ) h.positions h.size
  have b := combine_word (h.size.liftFin n) (c.count.liftFin n) p
    (Scan.Table.identity (c.count.liftFin n))
  have w := Atom.Probe.mapTables (l := fun i => (x i).D.gens)
    (fun i g => combine ((x i).ρ g) (1 : Perm (Fin (x i).colors.length))) h.group.count b
  apply Subsets.Read.write (x := fun i => (x i).request)
  exact ⟨h.group,h.size.add c.count,w,support_word h.size c h.left,support_word h.size c h.right⟩

theorem routine {k : ℕ} {S : CoprimeSolver}
    (h : Machine.Routine k Subsets.Request.t Subsets.Request.input (fun q => q.reply S)) :
    Machine.Routine k Rows.t input (fun q => q.output S) :=
  (Machine.Routine.pull h request).pre fun f w => (visible (x := f) w).ask

end Rows

end GIE.Records
