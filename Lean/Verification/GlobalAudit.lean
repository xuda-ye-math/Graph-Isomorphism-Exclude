module

import all GIE.Model.Encoding
import all GIE.Model.Graphs
import all GIE.Model.Answers
import all GIE.Backend.Explicit
import all GIE.Backend.Cells
import all GIE.Backend.FourPoints
import all GIE.Integration.Explicit
import all GIE.Integration.Providers
import all GIE.Model.Bound
import all GIE.Graphs.Threshold
import all GIE.Labels.Rows
import all GIE.Labels.Weights
import all GIE.Labels.Reply
import all GIE.Labels.Enumeration
import all GIE.Labels.Forward
import all GIE.Labels.Boundary
import all GIE.Labels.Input
import all GIE.Labels.Expansion
import all GIE.Machine.Scale
import all GIE.Machine.Loop
import all GIE.Machine.Weights
import all GIE.Machine.Records
import all GIE.Transport.Separation
import all GIE.Transport.Detect
import all GIE.Transport.Moments
import all GIE.Transport.Coordinates
import all GIE.Transport.Gram
import all GIE.Transport.PrimeBound
import all GIE.Transport.Projection
import all GIE.Transport.CommonPrime
import all GIE.Transport.Spans
import all GIE.Transport.Pivots
import all GIE.Transport.Square
import all GIE.Transport.Names
import all GIE.Transport.Levels
import all GIE.Transport.Restriction
import all GIE.Transport.Action
import all GIE.Transport.Representation
import all GIE.Transport.Step
import all GIE.Transport.Pair
import all GIE.Backend.Refine
import all GIE.Backend.Acting
import all GIE.Backend.Space
import all GIE.Transport.Series
import all GIE.Slots.Independence
import all GIE.Slots.Field
import all GIE.Slots.Powers
import all GIE.Slots.Index
import all GIE.Slots.Classical
import all GIE.Slots.Forms
import all GIE.Slots.Catalog
import all GIE.Slots.Projective
import all GIE.Slots.Leaf
import all GIE.Integration.Services
import all GIE.Machine.Branch
import all GIE.Machine.Collect
import all GIE.Backend.Tables
import all GIE.Backend.Cover
import all GIE.Backend.Ports
import all GIE.Machine.Routine
import all GIE.Machine.For
import all GIE.Machine.Vector
import all GIE.Backend.Dispatch
import all GIE.Backend.Array
import all GIE.Backend.Translate
import all GIE.Backend.Shift
import all GIE.Vectors.Induced
import all GIE.Vectors.Simple
import all GIE.Vectors.Read
import all GIE.Vectors.Positive
import all GIE.Integration.Coprime
import all GIE.Vectors.All
import all GIE.Vectors.Program
import all GIE.Vectors.Screen
import all GIE.Vectors.Range
import all GIE.Vectors.Query
import all GIE.Vectors.Average
import all GIE.Vectors.Select
import all GIE.Vectors.Selected
import all GIE.Backend.Diagonal
import all GIE.Backend.Simultaneous
import all GIE.Machine.First
import all GIE.Vectors.ArrowWord
import all GIE.Vectors.Visible
import all GIE.Vectors.Iterate
import all GIE.Vectors.Advance
import all GIE.Vectors.Minimal
import all GIE.Columns.Two
import all GIE.Columns.Four
import all GIE.Columns.Set
import all GIE.Columns.Roster
import all GIE.Columns.Support
import all GIE.Columns.Trim
import all GIE.Columns.Compact
import all GIE.Columns.Array
import all GIE.Columns.Test
import all GIE.Columns.Prime
import all GIE.Columns.Basis
import all GIE.Columns.Shift
import all GIE.Columns.Indices
import all GIE.Columns.Packet
import all GIE.Columns.Units
import all GIE.Machine.Init
import all GIE.Backend.Second
import all GIE.Subsets.Input
import all GIE.Subsets.Live
import all GIE.Subsets.Build
import all GIE.Subsets.Run
import all GIE.Subsets.State
import all GIE.Subsets.Program
import all GIE.Integration.Subsets
import all GIE.Machine.Unique
import all GIE.Machine.RecordLists
import all GIE.Records.Blocks
import all GIE.Records.Join
import all GIE.Records.Mass
import all GIE.Records.Pack
import all GIE.Records.Totals
import all GIE.Records.Encode
import all GIE.Records.Binary
import all GIE.Records.Recode
import all GIE.Nested.Letters
import all GIE.Nested.Induced
import all GIE.Nested.Compare
import all GIE.Nested.Request
import all GIE.Nested.Read
import all GIE.Nested.Lookup
import all GIE.Nested.Visible
import all GIE.Nested.Second
import all GIE.Nested.Program
import all GIE.Records.Coset
import all GIE.Records.Translate
import all GIE.Tuples.Positions
import all GIE.Tuples.Records
import all GIE.Tuples.Encode
import all GIE.Tuples.Program
import all GIE.Tuples.Coset
import all GIE.Tuples.Translate
import all GIE.Integration.Records
import all GIE.Backend.Identity
import all GIE.Machine.Pair
import all GIE.Hypergraph.Edges
import all GIE.Hypergraph.Pairs
import all GIE.Hypergraph.Input
import all GIE.Hypergraph.Extraction
import all GIE.Hypergraph.Program
import all GIE.Hypergraph.Size
import all GIE.Hypergraph.Incidence
import all GIE.Hypergraph.Price
import all GIE.Integration.Hypergraph
import all GIE.Closure.Count
import all GIE.Closure.Iteration
import all GIE.Closure.Refine
import all GIE.Closure.Stable
import all GIE.Closure.Equivariance
import all GIE.Closure.Histogram
import all GIE.Closure.Graphs
import all GIE.Closure.Formula
import all GIE.Closure.Update
import all GIE.Closure.Compute
import all GIE.Arrays.Basic
import all GIE.Arrays.Grid
import all GIE.Arrays.Predicates
import all GIE.Arrays.Index
import all GIE.Arrays.Packing
import all GIE.Occurrences.Rank
import all GIE.Occurrences.Lifts
import all GIE.Occurrences.Kernel
import all GIE.Occurrences.Numbered
import all GIE.Occurrences.Split
import all GIE.Candidates.Base
import all GIE.Occurrences.Lookup
import all GIE.Occurrences.Swaps
import all GIE.Candidates.Read
import all GIE.Lift.Batch
import all GIE.Lift.Refinement
import all GIE.Lift.Words
import all GIE.Lift.Request
import all GIE.Lift.Output
import all GIE.Lift.Routine
import all GIE.Lift.Stamp
import all GIE.Lift.Signature
import all GIE.Lift.Move
import all GIE.Lift.Sequence
import all GIE.Lift.Stage
import all GIE.Lift.Cells
import all GIE.Lift.Matrix
import all GIE.Lift.Run
import all GIE.Integration.Expansion
import all GIE.Machine.Reserve
import all GIE.Machine.Relocate
import all GIE.Backend.Strings
import all GIE.Actions.Product
import all GIE.Actions.Encode
import all GIE.Actions.Action
import all GIE.Actions.Projection
import all GIE.Pasting.Incidence
import all GIE.Pasting.Entry
import all GIE.Pasting.Write
import all GIE.Pasting.Paid
import all GIE.Pasting.Box
import all GIE.Pasting.Data
import all GIE.Pasting.Matrix
import all GIE.Pasting.Link
import all GIE.Pasting.Trial
import all GIE.Pasting.Constraints
import all GIE.Pasting.Play
import all GIE.Boundary.Frame
import all GIE.Boundary.Restriction
import all GIE.Boundary.Projection
import all GIE.Boundary.Read
import all GIE.Boundary.Project
import all GIE.Boundary.Merge
import all GIE.Graphs.Padding
import all GIE.Labels.Port
import all GIE.Lists.Index
import all GIE.Lists.Matching
import all GIE.Lists.Read
import all GIE.Lists.Job
import all GIE.Lists.Run
import all GIE.Machine.Arrays
import all GIE.Pieces.Piece
import all GIE.Pieces.Cut
import all GIE.Pieces.Transport
import all GIE.Pieces.Patch
import all GIE.Pieces.Paste
import all GIE.Arrays.Choose
import all GIE.Arrays.Paths
import all GIE.Pieces.Fibers
import all GIE.Pieces.Label
import all GIE.Pieces.Reindex
import all GIE.Pieces.Directory
import all GIE.Pieces.Query
import all GIE.Pieces.Trials
import all GIE.Pieces.Known
import all GIE.Pieces.Child
import all GIE.Pieces.Names
import all GIE.Pieces.Select
import all GIE.Pieces.Inputs
import all GIE.Saturation.Rank
import all GIE.Saturation.Stable
import all GIE.Saturation.Algebra
import all GIE.Saturation.Invariant
import all GIE.Saturation.Class
import all GIE.Saturation.Palette
import all GIE.Saturation.Access
import all GIE.Saturation.Update
import all GIE.Saturation.Compute
import all GIE.Cores.Growth
import all GIE.Cores.Transfer
import all GIE.Cores.Compute
import all GIE.Cores.Scenes
import all GIE.Cores.Cover
import all GIE.Cores.Launch
import all GIE.Cores.Compare
import all GIE.Cores.Program
import all GIE.Trees.Layer
import all GIE.Trees.Tree
import all GIE.Trees.Drop
import all GIE.Trees.Read
import all GIE.Trees.Build
import all GIE.Trees.Pass
import all GIE.Trees.Choice
import all GIE.Trees.Find
import all GIE.Tables.State
import all GIE.Tables.Base
import all GIE.Tables.Trace
import all GIE.Tables.Root
import all GIE.Tables.Access
import all GIE.Tables.Advance
import all GIE.Tables.Decide
import all GIE.Search.Colors
import all GIE.Search.Pins
import all GIE.Search.Greedy
import all GIE.Search.Read
import all GIE.Search.Ask
import all GIE.Search.Rows
import all GIE.Search.Reply
import all GIE.Groups.Trials
import all GIE.Groups.Collect
import all GIE.Groups.Chain
import all GIE.Groups.Packet
import all GIE.Groups.Cross
import all GIE.Groups.Input
import all GIE.Groups.Parse
import all GIE.Integration.Adaptive
import all GIE.Integration.Structure
import all GIE.Example.Book
import all GIE.Example.Match
import all GIE.Example.Ends
import all GIE.Descent.Totals
import all GIE.Descent.Parents
import all GIE.Descent.Stamp
import all GIE.Descent.Indices
import all GIE.Descent.Local
import all GIE.Descent.Code
import all GIE.Descent.Packets
import all GIE.Descent.Step
import all GIE.Descent.Lookup
import all GIE.Descent.Visible
import all GIE.Descent.PacketRead
import all GIE.Descent.Program
import all GIE.Descent.Refine
import all GIE.Descent.State
import all GIE.Descent.Iterate
import all GIE.Descent.Storage
import all GIE.Descent.Transition
import all GIE.Descent.Loop
import all GIE.Descent.Batch
import all GIE.Descent.Combine
import all GIE.Integration.Descent
import all GIE.Layers.Choose
import all GIE.Layers.Read
import all GIE.Layers.Bridge
import all GIE.Layers.Retract
import all GIE.Layers.Change
import all GIE.Layers.Points
import all GIE.Layers.Write
import all GIE.Layers.Duplicate
import all GIE.Orbits.Orbit
import all GIE.Orbits.Read
import all GIE.Orbits.Test
import all GIE.Orbits.Select
import all GIE.Orbits.Pairs
import all GIE.Orbits.PairTest
import all GIE.Simple.Coordinates
import all GIE.Simple.Projection
import all GIE.Simple.Letters
import all GIE.Simple.Diagonals
import all GIE.Simple.Elements
import all GIE.Simple.Local
import all GIE.Simple.Orders
import all GIE.Simple.Natural
import all GIE.Factors.Input
import all GIE.Factors.Assembly
import all GIE.Factors.Rule
import all GIE.Factors.Cutoff
import all GIE.Factors.Small
import all GIE.Factors.Large
import all GIE.Factors.Implementation
import all GIE.Factors.Plan
import all GIE.Labels.Complete
import all GIE.Integration.Strict
import all GIE.Scalars.Levels
import all GIE.Scalars.Difference
import all GIE.Scalars.Orbit
import all GIE.Scalars.Eigen
import all GIE.Scalars.Indices
import all GIE.Scalars.Sylow
import all GIE.Positions.Characters
import all GIE.Positions.Elementary
import all GIE.Positions.Index
import all GIE.Positions.Numbers
import all GIE.Positions.Plain
import all GIE.Positions.Direction
import all GIE.Positions.Select
import all GIE.Positions.Combine
import all GIE.Positions.Tensor
import all GIE.Positions.Operator
import all GIE.Positions.Packing
import all GIE.Positions.Budget
import all GIE.Positions.Bound
import all GIE.Scalars.Origin
import all GIE.Scalars.Image
import all GIE.Positions.Row
import all GIE.Directions.Entries
import all GIE.Directions.Corner
import all GIE.Directions.Slot
import all GIE.Directions.Component
import all GIE.Directions.Product
import all GIE.Directions.Read
import all GIE.Directions.Move
import all GIE.Directions.Deck
import all GIE.Directions.Visit
import all GIE.Directions.Planes
import all GIE.Directions.Write
import all GIE.Affine.Factor
import all GIE.Affine.Translation
import all GIE.Affine.Input
import all GIE.Affine.Images
import all GIE.Affine.Plan
import all GIE.Integration.Sharp
import all GIE.Flow.Tight
import all GIE.Flow.Obstacle
import all GIE.Flow.Matching
import all GIE.Flow.Paths
import all GIE.Flow.Spread
import all GIE.Flow.Loss
import all GIE.Flow.Band
import all GIE.Flow.Transfer
import all GIE.Packing.Assembly
import all GIE.Packing.Stem
import all GIE.Packing.Classes
import all GIE.Packing.Branch
import all GIE.Packing.Split
import all GIE.Packing.Forest
import all GIE.Packing.Clique
import all GIE.Packing.Partition
import all GIE.Packing.Domain
import all GIE.Packing.Boundary
import all GIE.Packing.Stable
import all GIE.Structure.Boundary
import all GIE.Density.Edges
import all GIE.Density.Arithmetic
import all GIE.Density.Deletion
import all GIE.Density.Cohesion
import all GIE.Density.Linkage
import all GIE.Density.Fork
import all GIE.Density.Bags
import all GIE.Density.Merge
import all GIE.Density.Cost
import all GIE.Density.Reduced
import all GIE.Density.Thick
import all GIE.Routes.Charges
import all GIE.Routes.Line
import all GIE.Routes.Family
import all GIE.Routes.Occupied
import all GIE.Routes.FreeEnd
import all GIE.Routes.Redirect
import all GIE.Routes.Clean
import all GIE.Routes.Initial
import all GIE.Routes.Select
import all GIE.Routes.Tubes
import all GIE.Routes.Middle
import all GIE.Routes.Subdivision
import all GIE.Drawing.Trace
import all GIE.Drawing.Lift
import all GIE.Drawing.Bound
import all GIE.Packing.Chain
import all GIE.Packing.Integrity
import all GIE.Seeds.Setup
import all GIE.Seeds.Blocks
import all GIE.Seeds.Cells
import all GIE.Seeds.Region
import all GIE.Seeds.Maximal
import all GIE.Seeds.Walk
import all GIE.Seeds.Leg
import all GIE.Seeds.Roles
import all GIE.Flow.Complete
import all GIE.Drawing.Arms
import all GIE.Seeds.Gates
import all GIE.Seeds.Layers
import all GIE.Seeds.Zone
import all GIE.Seeds.Reserve
import all GIE.Seeds.Fans
import all GIE.Seeds.Capacity
import all GIE.Seeds.Hinge
import all GIE.Seeds.Requests
import all GIE.Seeds.Optimal
import all GIE.Seeds.Routing
import all GIE.Seeds.Drawing
import all GIE.Counting.Coordinates
import all GIE.Counting.Uniform
import all GIE.Integration.Main
import all GIE.Labels.Compare
import all GIE.Labels.Program
import all GIE.Machine.RecordsFilter
import all GIE.Model.Short
import all GIE.Seeds.Collisions
import all GIE.Seeds.Escape
import all GIE.Seeds.Marginals
import all GIE.Seeds.Orbits
import all GIE.Seeds.Reject
import all GIE.Seeds.Triangles
import all GIE.Structure.Seed
import all GIE.Integration.Classification
import all GIE.Model.Literal
import all GIE.Anchors.Answer
import all GIE.Anchors.Digits
import all GIE.Anchors.Price
import all GIE.Anchors.Program
import all GIE.Anchors.Reply
import all GIE.Anchors.Trials
import all GIE.Anchors.Words
import all GIE.Closure.Trim
import all GIE.Cores.Route
import all GIE.Cores.Router
import all GIE.Crown.Columns
import all GIE.Crown.Obstruction
import all GIE.Integration.Anchors
import all GIE.Integration.Parameters
import all GIE.Integration.Preliminary
import all GIE.Integration.Race
import all GIE.Integration.Restriction
import all GIE.Integration.Seeds
import all GIE.Labels.Preliminary
import all GIE.Labels.Profile
import all GIE.Machine.Power
import all GIE.Parameters.Attempt
import all GIE.Parameters.Criterion
import all GIE.Parameters.Degree
import all GIE.Parameters.Depth
import all GIE.Parameters.Forest
import all GIE.Parameters.Program
import all GIE.Parameters.Propagation
import all GIE.Parameters.Recursive
import all GIE.Parameters.Rule
import all GIE.Parameters.Saving
import all GIE.Parameters.Screen
import all GIE.Race.Check
import all GIE.Race.Choice
import all GIE.Race.Program
import all GIE.Race.Tape
import all GIE.Restriction.Ancestor
import all GIE.Restriction.Compact
import all GIE.Restriction.Complement
import all GIE.Restriction.Decode
import all GIE.Restriction.Family
import all GIE.Restriction.Full
import all GIE.Restriction.Graphs
import all GIE.Restriction.Orders
import all GIE.Restriction.Program
import all GIE.Restriction.Project
import all GIE.Restriction.Seed
import all GIE.Restriction.Terminal
import all GIE.Selection.Check
import all GIE.Selection.Class
import all GIE.Selection.Compute
import all GIE.Selection.Core
import all GIE.Selection.Interior
import all GIE.Selection.Program
import all GIE.Selection.Read
import all GIE.Selection.Trials
import all GIE.Selection.Tuples
import all GIE.Selection.Witness
import all GIE.Trees.Settings
import all GIE.Triples.Access
import all GIE.Triples.Compute
import all GIE.Triples.Move
import all GIE.Triples.Rank
import all GIE.Triples.Stable
import all GIE.Triples.Store
import all GIE.WL.Atomic
import all GIE.WL.Compare
import all GIE.WL.Diagonal
import all GIE.WL.First
import all GIE.WL.Histogram
import all GIE.WL.Names
import all GIE.WL.Order
import all GIE.WL.Radix
import all GIE.WL.Relabel
import all GIE.WL.Sorted
import all GIE.WL.Standard
import all Equivalence.Classification
import all Equivalence.Coverage
import all Equivalence.Families
import Lean

/-! # Public contracts and transitive assumptions checked in one place -/

/- Graph promise, serialization, output recovery and cost model. -/
#print GIE.CliqueSubdivision
#print GIE.ExcludesCliqueSubdivision
#print GIE.PairEncoding
#print GIE.encodePair
#print GIE.reply
#print GIE.Correct
#print GI.GeneratesAut
#print GIE.FullCorrect
#print GIE.FullAnswers
#print GI.RAM.Program
#print GI.RAM.Op.cost
#print GI.RAM.step
#print GI.RAM.run
#print GI.RAM.RunsIn
#print GI.LogSquaredBudget
#print GIE.FullBound
#print GIE.UniformExclusion
#print GIE.Literal
#check GIE.literal_iff
#check GIE.full_cosets
#check GIE.FullBound.short
#check GIE.FullBound.total

/- The paid programs and the two graph-theoretic inputs supplied internally. -/
#check GIE.explicit_of_cfsg
#print GIE.Labels.BoundarySolver
#print GIE.CoprimeBound
#print GIE.SubsetBound
#print GIE.RecordBound
#print GIE.ListBound
#print GIE.Trees.BoundaryBound
#print GIE.Trees.SeedClass
#print GIE.Structure.width
#check GIE.boundary_estimate
#check GIE.seed_estimate

/- Input choices and vertex-group specification for the hypergraph consequence. -/
#print GIE.Hypergraph.BoundOn
#print GIE.Hypergraph.Bound
#print GIE.Hypergraph.MatrixBound
#print GIE.Hypergraph.Side.matrix
#check GIE.Hypergraph.row_bits
#print GIE.Hypergraph.Correct
#print GIE.Hypergraph.Generates
#print GIE.Hypergraph.Isomorphism
#print GIE.Hypergraph.price

/- Seed maps, ordinary and paired closures, and the tuple hypothesis. -/
#print GIE.Lift.Scene.Matches
#print GIE.Lift.Family
#print GIE.Lift.Family.accepts
#print GIE.Lift.Family.Answer
#print GIE.Lift.Expansion.Contract
#print GIE.Lift.Expansion.ExactOnFull
#print GIE.Lift.Expansion.reply
#print GIE.RestrictionBound
#check GIE.RestrictionBound.family
#print GIE.Restriction.SeedQuery.localMaps
#print GIE.Restriction.SeedQuery.input
#print GIE.Restriction.SeedQuery.word
#print GIE.CompactBound
#print GIE.Anchors.Roots
#print GIE.Anchors.Describes
#print GIE.Anchors.encode
#print GIE.Anchors.score
#print GIE.Anchors.budget
#print GIE.AnchorBound
#check GIE.AnchorBound.roots

/- Ordered joint refinement and one ordinary expansion per connected piece. -/
#print GIE.WL.atom
#print GIE.WL.joint
#print GIE.WL.signature
#print GIE.WL.pair
#print GIE.WL.qualifies
#print GIE.WL.leastClass
#check GIE.WL.chosen
#print GIE.Parameters.expansion
#print GIE.Parameters.Approved
#print GIE.Parameters.Range
#print GIE.Parameters.Successful
#check GIE.Parameters.test_iff
#check GIE.Selection.actual_tuple
#check GIE.Cores.Request.trial_count

/- Supplied parameters, actual batch prices and the unadvised execution. -/
#print GIE.Parameters.encode
#print GIE.ParameterBound
#check GIE.ParameterBound.success
#check GIE.ParameterBound.failed_iff
#print GIE.Labels.batchKeys
#print GIE.Labels.Preliminary.exponent
#print GIE.Labels.Preliminary.Solver
#print GIE.Parameters.Attempt.profile
#print GIE.PreliminaryBound
#print GIE.PreliminaryTransfer
#print GIE.RaceBound
#check GIE.RaceBound.execution
#check GIE.RaceBound.degree
#check GIE.Parameters.saving
#check GIE.Crown.obstruction

/- Classification is first a hypothesis, then a separate theorem application. -/
#print GI.CFSG
#check GIE.exclusion_of_cfsg
#check GIE.hypergraph_of_cfsg
#check GIE.incidence_of_cfsg
#check GI.Equivalence.axiomMath
#check GI.Equivalence.classification
#check GIE.exclusion
#check GIE.exclusion_checked
#check GIE.hypergraph
#check GIE.incidence

example : GI.CFSG → GIE.UniformExclusion := GIE.exclusion_of_cfsg
example : GI.CFSG := GI.Equivalence.classification
example : GIE.UniformExclusion := GIE.exclusion
example : ∃ (p : GI.RAM.Program) (a c : ℕ), GIE.FullBound p a c ∧ GIE.Literal p a c :=
  GIE.exclusion_checked
example : ∃ (p : GI.RAM.Program) (a c : ℕ), GIE.Hypergraph.Bound p a c :=
  GIE.hypergraph

example : ∃ (p : GI.RAM.Program) (a c : ℕ), GIE.Hypergraph.MatrixBound p a c :=
  GIE.incidence

#check GIE.restriction_of_cfsg
#check GIE.restriction
example : GI.CFSG → ∃ (p : GI.RAM.Program) (a c : ℕ), GIE.RestrictionBound p a c := GIE.restriction_of_cfsg
example : ∃ (p : GI.RAM.Program) (a c : ℕ), GIE.RestrictionBound p a c := GIE.restriction

#check GIE.compact_of_cfsg
#check GIE.compact
example : GI.CFSG → ∃ (p : GI.RAM.Program) (a c : ℕ), GIE.CompactBound p a c := GIE.compact_of_cfsg
example : ∃ (p : GI.RAM.Program) (a c : ℕ), GIE.CompactBound p a c := GIE.compact

#check GIE.anchors_of_cfsg
#check GIE.anchors
example : GI.CFSG → ∃ (p : GI.RAM.Program) (a c : ℕ), GIE.AnchorBound p a c := GIE.anchors_of_cfsg
example : ∃ (p : GI.RAM.Program) (a c : ℕ), GIE.AnchorBound p a c := GIE.anchors

#check GIE.parameters_of_cfsg
#check GIE.parameters
example : GI.CFSG → ∃ (p : GI.RAM.Program) (a c : ℕ), GIE.ParameterBound p a c := GIE.parameters_of_cfsg
example : ∃ (p : GI.RAM.Program) (a c : ℕ), GIE.ParameterBound p a c := GIE.parameters

#check GIE.preliminary_of_cfsg
#check GIE.preliminary
example : GI.CFSG → GIE.PreliminaryTransfer := GIE.preliminary_of_cfsg
example : GIE.PreliminaryTransfer := GIE.preliminary

#check GIE.race_of_cfsg
#check GIE.race
example : GI.CFSG → ∃ (p : GI.RAM.Program) (a c : ℕ), GIE.RaceBound p a c := GIE.race_of_cfsg
example : ∃ (p : GI.RAM.Program) (a c : ℕ), GIE.RaceBound p a c := GIE.race

set_option maxHeartbeats 800000 in
open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let auditNames := [
    ``GIE.exists_encoding,
    ``GIE.reordered,
    ``GIE.PairEncoding.orders,
    ``GIE.PairEncoding.unique,
    ``GIE.PairEncoding.length_ge,
    ``GIE.PairEncoding.length_le,
    ``GIE.no_suffix,
    ``GIE.fullAnswers_iff,
    ``GIE.fullAnswers_self,
    ``GIE.reply_unequal,
    ``GIE.exact_witness,
    ``GIE.full_cosets,
    ``GIE.ExcludesCliqueSubdivision.of_injective,
    ``GIE.ExcludesCliqueSubdivision.induce,
    ``GIE.at_actual_order,
    ``GIE.FullBound.total,
    ``GIE.FullBound.execution,
    ``GIE.Backend.call_iff,
    ``GIE.Backend.price,
    ``GIE.Backend.wire_orientation,
    ``GIE.Backend.FourPoints.denominator_strict,
    ``GIE.Backend.FourPoints.kernel_all,
    ``GIE.Backend.three_points,
    ``GIE.providers_of_cfsg,
    ``GIE.explicit_of_cfsg,
    ``GIE.Threshold.boundary_budget,
    ``GIE.Labels.key_test,
    ``GIE.Labels.two_sided_test,
    ``GIE.Labels.Correct.full,
    ``GIE.Labels.differences,
    ``GIE.Labels.Correct.output_length,
    ``GIE.Labels.forward_move,
    ``GIE.Labels.forward_self,
    ``GIE.Labels.decode_witness,
    ``GIE.Labels.forward_cycle,
    ``GIE.Labels.distinct_orders,
    ``GIE.Labels.count_candidates,
    ``GIE.Labels.solve_correct,
    ``GIE.Labels.solve_empty,
    ``GIE.Labels.solve_small,
    ``GIE.Wire.records_length,
    ``GIE.Wire.partial_width,
    ``GIE.Machine.iterate,
    ``GIE.Labels.Expansion.implementation,
    ``GIE.Machine.factorial_price,
    ``GIE.Labels.factorial_service,
    ``GIE.Labels.factorial_solver,
    ``GIE.Transport.support_bound,
    ``GIE.Transport.detect,
    ``GIE.Transport.gram_iff,
    ``GIE.Transport.Covers.square,
    ``GIE.Transport.final_test,
    ``GIE.Transport.integral_project,
    ``GIE.Transport.integer_certificate,
    ``GIE.Transport.certificate_mod,
    ``GIE.Transport.large_prime,
    ``GIE.Transport.common_prime,
    ``GIE.Transport.characteristic_safe,
    ``GIE.Transport.compact_spans,
    ``GIE.Transport.compact_test,
    ``GIE.Transport.compact_size,
    ``GIE.Transport.safe_levels,
    ``GIE.Transport.advance,
    ``GIE.Transport.passes_move,
    ``GIE.Transport.Chart.mul,
    ``GIE.Transport.Round.exact,
    ``GIE.Transport.Round.dimension,
    ``GIE.Transport.pair_exact,
    ``GIE.Fiber.place_exact,
    ``GIE.Acting.coprime,
    ``GIE.Space.dimension,
    ``GIE.Transport.chooseSieve,
    ``GIE.Transport.transport_exact,
    ``GIE.Slots.scalar_bound,
    ``GIE.Slots.field_size,
    ``GIE.Slots.Roots.classicalFamily,
    ``GIE.Slots.simple_index,
    ``GIE.Slots.projective_index,
    ``GIE.Slots.slot_index,
    ``GIE.Slots.slots,
    ``GIE.backends,
    ``GIE.Machine.Routine.branch,
    ``GIE.Machine.Routine.loop,
    ``GIE.Machine.Routine.collect,
    ``GIE.Machine.Routine.vector,
    ``GIE.Acting.receive_correct,
    ``GIE.Backend.Tables.array,
    ``GIE.Cells.shift_answers,
    ``GIE.Induced.exact,
    ``GIE.Vectors.Simple.grid_exact,
    ``GIE.Vectors.Simple.routine,
    ``GIE.Vectors.stable_of_le,
    ``GIE.Vectors.nonzero_map,
    ``GIE.Vectors.arrows_iff,
    ``GIE.Vectors.candidate_span,
    ``GIE.Vectors.Chosen.exists_live,
    ``GIE.Vectors.Query.Screen.obtainRows,
    ``GIE.Vectors.Query.Screen.drops,
    ``GIE.Vectors.Query.invariant,
    ``GIE.Vectors.Query.tests,
    ``GIE.Backend.Tables.simultaneous,
    ``GIE.Vectors.Query.Read.stage,
    ``GIE.Vectors.Query.slot,
    ``GIE.Vectors.Query.routine,
    ``GIE.coprime_of_cfsg,
    ``GIE.Columns.choose,
    ``GIE.Columns.trimmed,
    ``GIE.Columns.find_prime,
    ``GIE.Columns.shift_entry,
    ``GIE.Columns.pair_word,
    ``GIE.Columns.pair_image,
    ``GIE.Columns.write_query,
    ``GIE.Columns.fourth_word,
    ``GIE.Columns.tensor_image,
    ``GIE.Machine.Routine.started,
    ``GIE.second_table,
    ``GIE.Subsets.Read.start,
    ``GIE.Subsets.Active.query,
    ``GIE.Subsets.live_program,
    ``GIE.Subsets.Request.bounded,
    ``GIE.Subsets.routine,
    ``GIE.subsets_service,
    ``GIE.subsets_of_cfsg,
    ``GIE.Wire.Records.dedup,
    ``GIE.Records.blocks_push,
    ``GIE.Records.Weighted.same_graph,
    ``GIE.Records.pack_equiv,
    ``GIE.Records.support_word,
    ``GIE.Records.Rows.correct,
    ``GIE.Records.Rows.routine,
    ``GIE.Records.Weighted.recode,
    ``GIE.Nested.necessary,
    ``GIE.Nested.compare,
    ``GIE.Nested.Live.exact,
    ``GIE.Nested.Active.second,
    ``GIE.Nested.routine,
    ``GIE.Records.Rows.Coset.exact,
    ``GIE.Records.Rows.Coset.routine,
    ``GIE.Tuples.injective,
    ``GIE.Tuples.exact,
    ``GIE.Tuples.Request.correct,
    ``GIE.Tuples.Request.Coset.exact,
    ``GIE.Tuples.Request.Coset.routine,
    ``GIE.records_of_cfsg,
    ``GIE.tuples_of_cfsg,
    ``GIE.Fiber.stabilizer,
    ``GIE.Fiber.witness,
    ``GIE.Hypergraph.spec,
    ``GIE.Hypergraph.correct,
    ``GIE.Hypergraph.program,
    ``GIE.Hypergraph.paid,
    ``GIE.Hypergraph.convert,
    ``GIE.hypergraph_of_cfsg,
    ``GIE.Closure.stable,
    ``GIE.Closure.least,
    ``GIE.Closure.cl_mono,
    ``GIE.Closure.idempotent,
    ``GIE.Closure.equivariant,
    ``GIE.Closure.histogram,
    ``GIE.Closure.ordinary_counts,
    ``GIE.Closure.execute,
    ``GIE.Closure.ordinary_mask,
    ``GIE.Closure.paired_mask,
    ``GIE.Occurrences.cover_small,
    ``GIE.Occurrences.Family.contained,
    ``GIE.Occurrences.Family.complete,
    ``GIE.Candidate.compress_eq,
    ``GIE.Lift.Scene.signature_equal,
    ``GIE.Lift.Batch.cover,
    ``GIE.Lift.Expansion.complete,
    ``GIE.Lift.Expansion.routine,
    ``GIE.expansion_service,
    ``GIE.closure_of_cfsg,
    ``GIE.Machine.Reserve.continuation,
    ``GIE.Machine.Reserve.charge,
    ``GIE.Machine.Routine.reserve,
    ``GIE.Backend.Tables.strings,
    ``GIE.Pasting.Entry.correct,
    ``GIE.Pasting.Box.routine,
    ``GIE.Pasting.Trial.sound,
    ``GIE.Pasting.Trial.complete,
    ``GIE.Pasting.Trial.short,
    ``GIE.Pasting.Trial.routine,
    ``GIE.Boundary.agree,
    ``GIE.Boundary.adjust,
    ``GIE.Boundary.Shows.unique,
    ``GIE.Boundary.Shows.mul,
    ``GIE.Boundary.Shows.symm,
    ``GIE.Boundary.Shows.one,
    ``GIE.Boundary.restriction,
    ``GIE.Boundary.Projection.exact,
    ``GIE.Boundary.Image.exact,
    ``GIE.Boundary.Image.word,
    ``GIE.Boundary.compact_short,
    ``GIE.Boundary.unite_exact,
    ``GIE.Boundary.unite_word,
    ``GIE.Threshold.slow_limit,
    ``GIE.Labels.enumeration_exact,
    ``GIE.Labels.paid_port,
    ``GIE.Lists.Index.Law.matches,
    ``GIE.Lists.Index.Visible.batch_word,
    ``GIE.Lists.Job.accepts,
    ``GIE.Lists.Job.routine,
    ``GIE.Machine.Routine.view,
    ``GIE.Machine.Routine.grid,
    ``GIE.Pieces.Piece.closed,
    ``GIE.Pieces.Piece.maps_mul,
    ``GIE.Pieces.Piece.maps_inv,
    ``GIE.Pieces.Cut.tag_eq,
    ``GIE.Pieces.Cut.Transport.permute,
    ``GIE.Pieces.Cut.Patch.paste,
    ``GIE.Arrays.path_iff,
    ``GIE.Arrays.Board.paths,
    ``GIE.Arrays.Truth.word,
    ``GIE.Pieces.Cut.together,
    ``GIE.Pieces.Cut.patch,
    ``GIE.Pieces.Cut.Related.eq,
    ``GIE.Pieces.Cut.related,
    ``GIE.Pieces.Cut.Transport.same,
    ``GIE.Pieces.Cut.base_of_rows,
    ``GIE.Pieces.Cut.Directory.exact,
    ``GIE.Pieces.Query.match_cell,
    ``GIE.Pieces.Query.covered,
    ``GIE.Pieces.Query.sound,
    ``GIE.Pieces.Query.complete,
    ``GIE.Pieces.Query.exact,
    ``GIE.Pieces.Query.short,
    ``GIE.Pieces.Cut.Known.child,
    ``GIE.Pieces.Cut.Known.labels,
    ``GIE.Pieces.Query.trial,
    ``GIE.Pieces.Query.routine,
    ``GIE.Saturation.exact,
    ``GIE.Saturation.bound,
    ``GIE.Saturation.uniform,
    ``GIE.Saturation.coherent,
    ``GIE.Saturation.moved,
    ``GIE.Saturation.pick_exists,
    ``GIE.Saturation.controlled,
    ``GIE.Saturation.invariant,
    ``GIE.Saturation.table_bound,
    ``GIE.Saturation.reach_board,
    ``GIE.Saturation.update,
    ``GIE.Saturation.compute,
    ``GIE.Saturation.selected_mask,
    ``GIE.Cores.last,
    ``GIE.Cores.small_prior,
    ``GIE.Cores.empty,
    ``GIE.Cores.full,
    ``GIE.Cores.prior_map,
    ``GIE.Cores.core_map,
    ``GIE.Cores.core_known,
    ``GIE.Cores.anchor,
    ``GIE.Cores.Test.covers,
    ``GIE.Cores.Test.short,
    ``GIE.Cores.Test.routine,
    ``GIE.Cores.Compare.cover,
    ``GIE.Cores.Compare.short,
    ``GIE.Cores.Compare.exact,
    ``GIE.Cores.Compare.routine,
    ``GIE.Trees.Layer.keep,
    ``GIE.Trees.Ink.at_child,
    ``GIE.Trees.Ink.pass,
    ``GIE.Trees.structural,
    ``GIE.Trees.large,
    ``GIE.Trees.Ink.Known.test,
    ``GIE.Trees.PairInput.bounded,
    ``GIE.Trees.PairInput.linear,
    ``GIE.Trees.Round.choose,
    ``GIE.Tables.Solved.law,
    ``GIE.Tables.Solved.lower,
    ``GIE.Tables.child,
    ``GIE.Tables.unit_cell,
    ``GIE.Tables.next_data,
    ``GIE.Tables.root_hit,
    ``GIE.Tables.advance,
    ``GIE.Tables.length,
    ``GIE.Tables.table,
    ``GIE.Tables.decide_pair,
    ``GIE.Search.pass_color,
    ``GIE.Search.forced,
    ``GIE.Search.tested,
    ``GIE.Search.continues,
    ``GIE.Search.forcedRows_hit,
    ``GIE.Search.image,
    ``GIE.Search.answer_spec,
    ``GIE.Search.Ask.check,
    ``GIE.Search.Ask.build,
    ``GIE.Search.Ask.solve,
    ``GIE.Groups.cross,
    ``GIE.Groups.Side.exact,
    ``GIE.Groups.Side.full,
    ``GIE.Groups.Side.group,
    ``GIE.Groups.Packet.valid,
    ``GIE.Groups.Packet.correct,
    ``GIE.Groups.Packet.compare,
    ``GIE.Groups.Packet.run,
    ``GIE.Groups.Input.least,
    ``GIE.Groups.Input.linear,
    ``GIE.Groups.Input.width,
    ``GIE.Groups.Input.valid,
    ``GIE.Groups.split_rows,
    ``GIE.Groups.read_edges,
    ``GIE.Groups.Input.program,
    ``GIE.word_size,
    ``GIE.adaptive_of_cfsg,
    ``GIE.first_adaptive,
    ``GIE.Adaptive.apply,
    ``GIE.first_exclusion,
    ``GIE.sharp_exclusion,
    ``GIE.Example.degrees,
    ``GIE.Example.number,
    ``GIE.Example.make_surj,
    ``GIE.Example.count,
    ``GIE.Example.opening,
    ``GIE.Descent.by_parts,
    ``GIE.Descent.rekey,
    ``GIE.Descent.Carries.up,
    ``GIE.Descent.Carries.present,
    ``GIE.Descent.Stamp.same,
    ``GIE.Descent.send_mul,
    ``GIE.Descent.delta_mul,
    ``GIE.Descent.Stamp.correct,
    ``GIE.Descent.Stamp.equivariant,
    ``GIE.Descent.Stamp.step,
    ``GIE.Descent.Step.correct,
    ``GIE.Descent.Step.next_spec,
    ``GIE.Descent.Step.program,
    ``GIE.Descent.Step.run,
    ``GIE.Descent.Node.finished,
    ``GIE.Descent.Node.increase,
    ``GIE.Descent.Task.terminal,
    ``GIE.Descent.Node.size,
    ``GIE.Descent.Turn.run,
    ``GIE.Descent.Task.run,
    ``GIE.Descent.batch_iff,
    ``GIE.Descent.intersection,
    ``GIE.Descent.correct,
    ``GIE.Descent.execute,
    ``GIE.port_of_provider,
    ``GIE.list_of_provider,
    ``GIE.adaptive_of_provider,
    ``GIE.exclusion_of_provider,
    ``GIE.Descent.Gap.incomplete,
    ``GIE.Descent.Gap.supplement,
    ``GIE.Descent.Gap.chief,
    ``GIE.Descent.Gap.Given.selected,
    ``GIE.Descent.Gap.Given.comm_bit,
    ``GIE.Descent.Gap.comm_split,
    ``GIE.Descent.Gap.retract_left,
    ``GIE.Descent.Gap.retract_right,
    ``GIE.Descent.Gap.Given.change,
    ``GIE.Descent.Gap.Given.retract,
    ``GIE.Descent.Gap.provider,
    ``GIE.Descent.Gap.points_fixed,
    ``GIE.Descent.Gap.Detector.build,
    ``GIE.Descent.Gap.Probe.fixed,
    ``GIE.Descent.Gap.Probe.complete,
    ``GIE.Descent.Gap.Probe.Visible.shown,
    ``GIE.Descent.Gap.Probe.Visible.test,
    ``GIE.Descent.Gap.Trials.run,
    ``GIE.Descent.Gap.Detector.matched,
    ``GIE.Descent.Gap.Presented.finish,
    ``GIE.Descent.Gap.overlap_normal,
    ``GIE.Descent.Gap.Chart.separate,
    ``GIE.Descent.Gap.Chart.detects,
    ``GIE.Descent.Gap.Chart.kills,
    ``GIE.Descent.Gap.Chart.independent,
    ``GIE.Descent.Gap.Chart.element_split,
    ``GIE.Descent.Gap.Chart.order_small,
    ``GIE.Descent.Gap.Chart.order_present,
    ``GIE.Descent.Gap.Chart.natural_split,
    ``GIE.Descent.Gap.fromPiece,
    ``GIE.Descent.Gap.member,
    ``GIE.Descent.Gap.assemble,
    ``GIE.Descent.Gap.realizes,
    ``GIE.Descent.Gap.small_case,
    ``GIE.Descent.Gap.Large.complete,
    ``GIE.Descent.Gap.Large.visible,
    ``GIE.Descent.Gap.Large.solve,
    ``GIE.Descent.Gap.product_plan,
    ``GIE.Descent.Gap.nonabelian_plan,
    ``GIE.Labels.Port.full_correct,
    ``GIE.Labels.Port.run_full,
    ``GIE.boundary_of_provider,
    ``GIE.strict_of_abelian,
    ``GIE.Scalars.exhaust,
    ``GIE.Scalars.vanish,
    ``GIE.Scalars.Record.period_bound,
    ``GIE.Scalars.pair_period,
    ``GIE.Scalars.scalar,
    ``GIE.Positions.character_count,
    ``GIE.Positions.stationary,
    ``GIE.Positions.elementary,
    ``GIE.Positions.rotation_bound,
    ``GIE.Positions.Choice.cost,
    ``GIE.Positions.Choice.proportional,
    ``GIE.Positions.plain,
    ``GIE.Positions.local_group,
    ``GIE.Positions.turn,
    ``GIE.Positions.still,
    ``GIE.Positions.tensor_ne,
    ``GIE.Positions.tensor_scale,
    ``GIE.Positions.tensor_partial,
    ``GIE.Positions.realized,
    ``GIE.Positions.operator_ne,
    ``GIE.Positions.scales,
    ``GIE.Positions.parts,
    ``GIE.Positions.rest,
    ``GIE.Positions.total,
    ``GIE.Positions.bound,
    ``GIE.Scalars.period_on_origin,
    ``GIE.Scalars.index_exact,
    ``GIE.Positions.live,
    ``GIE.Positions.hits,
    ``GIE.Positions.stabilizes,
    ``GIE.Directions.entries,
    ``GIE.Directions.corner,
    ``GIE.Directions.answer,
    ``GIE.Directions.embedded,
    ``GIE.Directions.table,
    ``GIE.Directions.product,
    ``GIE.Directions.index_num,
    ``GIE.Directions.seed_eval,
    ``GIE.Directions.moved,
    ``GIE.Directions.equal,
    ``GIE.Directions.fits,
    ``GIE.Directions.Deck.covers,
    ``GIE.Directions.Deck.injective,
    ``GIE.Directions.Deck.at_step,
    ``GIE.Directions.Known.representatives,
    ``GIE.Directions.Known.step,
    ``GIE.Directions.Known.value,
    ``GIE.Directions.Deck.direct,
    ``GIE.Directions.Deck.fixed,
    ``GIE.Directions.Deck.shifted,
    ``GIE.Directions.Known.table,
    ``GIE.Descent.Gap.elementary_simple,
    ``GIE.Descent.Gap.degree_limit,
    ``GIE.Descent.Gap.dimension_limit,
    ``GIE.Descent.Gap.shift_trivial,
    ``GIE.Descent.Gap.shift_upper,
    ``GIE.Descent.Gap.shift_surjective,
    ``GIE.Descent.Gap.elementary_data,
    ``GIE.Descent.Gap.board_data,
    ``GIE.Descent.Gap.translate_table,
    ``GIE.Descent.Gap.affine_images,
    ``GIE.Descent.Gap.affine_shown,
    ``GIE.Descent.Gap.abelian_plan,
    ``GIE.descent_of_cfsg,
    ``GIE.list_of_cfsg,
    ``GIE.boundary_of_cfsg,
    ``GIE.adaptive_sharp,
    ``GIE.exclusion_of_estimates,
    ``GIE.Flow.Link.together,
    ``GIE.Flow.Link.separate,
    ``GIE.Flow.Link.barrier,
    ``GIE.Flow.Link.matching,
    ``GIE.Flow.Matching.separate,
    ``GIE.Flow.Matching.arrives,
    ``GIE.Flow.Matching.inside,
    ``GIE.Flow.spread,
    ``GIE.Flow.Band.propagate,
    ``GIE.Flow.Flexible.extend,
    ``GIE.Flow.Flexible.prepend,
    ``GIE.Packing.Scheme.join,
    ``GIE.Packing.Scheme.stem,
    ``GIE.Packing.forest,
    ``GIE.Packing.pack,
    ``GIE.Packing.subdivision,
    ``GIE.Packing.forbidden,
    ``GIE.Packing.Partition.network,
    ``GIE.Packing.Partition.boundary,
    ``GIE.Structure.boundary,
    ``GIE.Density.obtain_minimal,
    ``GIE.Density.Minimal.cohesive,
    ``GIE.Density.Cohesive.link,
    ``GIE.Density.Minimal.fork,
    ``GIE.Density.merge_cost,
    ``GIE.Density.reduce,
    ``GIE.Density.many,
    ``GIE.Density.dense_bags,
    ``GIE.Routes.Optimal.associate,
    ``GIE.Routes.Optimal.many,
    ``GIE.Routes.initial,
    ``GIE.Routes.rows,
    ``GIE.Routes.middle,
    ``GIE.Routes.Middle.apart,
    ``GIE.Routes.realize,
    ``GIE.Routes.force,
    ``GIE.Routes.sparse,
    ``GIE.Drawing.Diagram.lift,
    ``GIE.Drawing.Diagram.bound,
    ``GIE.Packing.Network.chain,
    ``GIE.Packing.Partition.intact,
    ``GIE.Seeds.Setup.identify,
    ``GIE.Seeds.Setup.fiber_large,
    ``GIE.Seeds.Setup.Component.full,
    ``GIE.Seeds.Setup.central,
    ``GIE.Seeds.Setup.shortest,
    ``GIE.Seeds.Setup.Leg.unique,
    ``GIE.Seeds.Setup.cross.small,
    ``GIE.Flow.Band.prepend,
    ``GIE.Flow.Band.denials,
    ``GIE.Flow.Band.full,
    ``GIE.Drawing.arms,
    ``GIE.Drawing.Arm.join,
    ``GIE.Seeds.Setup.apart,
    ``GIE.Seeds.Setup.Minimum.gates,
    ``GIE.Seeds.Setup.Leg.band,
    ``GIE.Seeds.Setup.Leg.local_loss,
    ``GIE.Seeds.reserves,
    ``GIE.Seeds.Setup.Leg.capacity,
    ``GIE.Seeds.Setup.hinge,
    ``GIE.Seeds.Setup.Hinge.incident,
    ``GIE.Seeds.Setup.Plan.sum,
    ``GIE.Seeds.Setup.Plan.extend,
    ``GIE.Seeds.Setup.maximal,
    ``GIE.Seeds.Setup.Routing.diagram,
    ``GIE.Seeds.Setup.Plan.bound,
    ``GIE.Counting.Uniform.lift,
    ``GIE.Counting.rare_escape,
    ``GIE.Counting.recover,
    ``GIE.Seeds.Setup.Leg.rare,
    ``GIE.Seeds.Setup.Plan.collisions,
    ``GIE.Seeds.Setup.projection,
    ``GIE.Seeds.Setup.endpoints,
    ``GIE.Seeds.Setup.startPivot,
    ``GIE.Seeds.Setup.endPivot,
    ``GIE.Seeds.Setup.Hinge.escape,
    ``GIE.Seeds.Setup.impossible,
    ``GIE.Structure.seed_class,
    ``GIE.Structure.wide,
    ``GIE.Structure.seed_width,
    ``GIE.boundary_estimate,
    ``GIE.seed_estimate,
    ``GIE.first_of_cfsg,
    ``GIE.FullBound.short,
    ``GIE.short_budget,
    ``GIE.exclusion_of_cfsg,
    ``GIE.exclusion,
    ``GIE.exclusion_checked,
    ``GIE.hypergraph,
    ``GIE.Hypergraph.row_bits,
    ``GIE.Hypergraph.decodeRow,
    ``GIE.Hypergraph.decodeRows,
    ``GIE.Hypergraph.readMatrix,
    ``GIE.Hypergraph.readIncidence,
    ``GIE.Hypergraph.matrix_size,
    ``GIE.Hypergraph.matrix_paid,
    ``GIE.Hypergraph.incidence_paid,
    ``GIE.Hypergraph.export_program,
    ``GIE.incidence_of_cfsg,
    ``GIE.incidence,
    ``GIE.literal_iff,
    ``GIE.Anchors.paints,
    ``GIE.Anchors.closed,
    ``GIE.Anchors.Pair.available,
    ``GIE.Anchors.Pair.possible,
    ``GIE.Anchors.Pair.spanning,
    ``GIE.Anchors.Pair.trial_iff,
    ``GIE.Anchors.Pair.sound,
    ``GIE.Anchors.Pair.complete,
    ``GIE.Anchors.Pair.exact,
    ``GIE.Anchors.read_digit,
    ``GIE.Anchors.read_hits,
    ``GIE.Anchors.support_mask,
    ``GIE.Anchors.read_ink,
    ``GIE.Anchors.paint_visible,
    ``GIE.Anchors.unit_word,
    ``GIE.Anchors.score_mono,
    ``GIE.Anchors.budget_mono,
    ``GIE.Anchors.tuple_bound,
    ``GIE.Anchors.parameter_bound,
    ``GIE.Anchors.room,
    ``GIE.Anchors.convert,
    ``GIE.Anchors.Problem.fits,
    ``GIE.Anchors.Problem.base,
    ``GIE.Anchors.Problem.exponent,
    ``GIE.Anchors.Problem.implementation,
    ``GIE.Anchors.Pair.decode,
    ``GIE.Anchors.Pair.receive,
    ``GIE.Anchors.Problem.read,
    ``GIE.Anchors.Problem.Known.left,
    ``GIE.Anchors.Problem.Known.right,
    ``GIE.Anchors.Problem.transport,
    ``GIE.Anchors.Problem.send,
    ``GIE.Anchors.Problem.same,
    ``GIE.Anchors.Problem.cross,
    ``GIE.Anchors.Problem.run,
    ``GIE.Anchors.Pair.valid,
    ``GIE.Anchors.Pair.group,
    ``GIE.Anchors.Problem.accepts,
    ``GIE.Anchors.Problem.first,
    ``GIE.Anchors.Problem.second,
    ``GIE.Anchors.Problem.valid,
    ``GIE.Anchors.describes,
    ``GIE.Anchors.Pair.read,
    ``GIE.Anchors.Pair.Visible.write,
    ``GIE.Anchors.Pair.Visible.source_num,
    ``GIE.Anchors.Pair.send,
    ``GIE.Anchors.Pair.filter_word,
    ``GIE.Anchors.Pair.run,
    ``GIE.Anchors.ink_eq,
    ``GIE.Anchors.support_name,
    ``GIE.Anchors.moved,
    ``GIE.Anchors.ink_move,
    ``GIE.Anchors.Roots.spans,
    ``GIE.Closure.Padding.trim,
    ``GIE.Closure.trimmed_amount,
    ``GIE.Closure.Padding.closure,
    ``GIE.Cores.route_zero,
    ``GIE.Cores.route_positive,
    ``GIE.Cores.route_map,
    ``GIE.Cores.Request.trial_count,
    ``GIE.Cores.Request.cover,
    ``GIE.Cores.route_known,
    ``GIE.Cores.Request.routine,
    ``GIE.Crown.faithful,
    ``GIE.Crown.untouched,
    ``GIE.Crown.copy,
    ``GIE.Crown.too_large,
    ``GIE.Crown.obstruction,
    ``GIE.anchors_of_cfsg,
    ``GIE.AnchorBound.roots,
    ``GIE.parameter_reply_nonempty,
    ``GIE.parameters_of_cfsg,
    ``GIE.ParameterBound.success,
    ``GIE.ParameterBound.failed_iff,
    ``GIE.using_preliminary,
    ``GIE.preliminary_of_cfsg,
    ``GIE.race_of_cfsg,
    ``GIE.RaceBound.degree,
    ``GIE.RaceBound.execution,
    ``GIE.restriction_of_cfsg,
    ``GIE.compact_of_cfsg,
    ``GIE.Labels.Preliminary.mono,
    ``GIE.Labels.Preliminary.price_le,
    ``GIE.Labels.Preliminary.lower,
    ``GIE.Labels.Preliminary.positive,
    ``GIE.Labels.Preliminary.upper,
    ``GIE.Labels.Preliminary.Solver.run,
    ``GIE.Labels.batch_mem,
    ``GIE.Labels.largest_iff,
    ``GIE.Labels.largest_le,
    ``GIE.Labels.below_peak,
    ``GIE.Labels.peak_iff,
    ``GIE.Labels.Schedule.raise,
    ``GIE.Machine.Power.write,
    ``GIE.Machine.Power.read,
    ``GIE.Machine.Power.grow,
    ``GIE.Parameters.Attempt.size_bound,
    ``GIE.Parameters.Attempt.read,
    ``GIE.Parameters.Attempt.exponent,
    ``GIE.Parameters.Attempt.parse,
    ``GIE.Parameters.checked_pieces,
    ``GIE.Parameters.works_iff,
    ``GIE.Parameters.Valid.widen,
    ``GIE.Parameters.single_component,
    ``GIE.Parameters.by_degree,
    ``GIE.Parameters.fallback,
    ``GIE.Parameters.blank,
    ``GIE.Parameters.Ready.child,
    ``GIE.Parameters.ready,
    ``GIE.Parameters.pass,
    ``GIE.Parameters.valid_iff,
    ``GIE.Parameters.root_iff,
    ``GIE.Parameters.test_iff,
    ``GIE.Parameters.Attempt.test,
    ``GIE.Parameters.Attempt.send,
    ``GIE.Parameters.Attempt.using_lists,
    ``GIE.Parameters.Attempt.run,
    ``GIE.Parameters.Attempt.implement,
    ``GIE.Parameters.Attempt.implementation,
    ``GIE.Parameters.max_degree,
    ``GIE.Parameters.adjacent_limit,
    ``GIE.Parameters.pair_reaches,
    ``GIE.Parameters.full_reach,
    ``GIE.Parameters.one_root,
    ``GIE.Parameters.empty,
    ``GIE.Parameters.Valid.accepts,
    ``GIE.Parameters.Valid.rim,
    ``GIE.Parameters.Valid.child,
    ``GIE.Parameters.components,
    ``GIE.Parameters.shrinks,
    ``GIE.Parameters.root_eq,
    ``GIE.Parameters.expansion_eq,
    ``GIE.Parameters.pick_iff,
    ``GIE.Parameters.scale_bounds,
    ``GIE.Parameters.absorb,
    ``GIE.Parameters.cheaper,
    ``GIE.Parameters.saving,
    ``GIE.Parameters.at_most,
    ``GIE.Parameters.maximum,
    ``GIE.Parameters.range_test,
    ``GIE.Parameters.score_num,
    ``GIE.Parameters.capacity,
    ``GIE.Parameters.successful_test,
    ``GIE.Race.split,
    ``GIE.Race.screen,
    ``GIE.Race.count_num,
    ``GIE.Race.table,
    ``GIE.Race.exists_test,
    ``GIE.Race.chosen_num,
    ``GIE.Race.included,
    ``GIE.Race.terminates,
    ``GIE.Race.at_stop,
    ``GIE.Race.before,
    ``GIE.Race.wins,
    ``GIE.Race.best,
    ``GIE.Race.success,
    ``GIE.Race.exact_rank,
    ``GIE.Race.fits,
    ``GIE.Race.base,
    ``GIE.Race.power,
    ``GIE.Race.stages,
    ``GIE.Race.sizes,
    ``GIE.Race.search,
    ``GIE.Race.implementation,
    ``GIE.Race.convert,
    ``GIE.Race.read,
    ``GIE.Race.write,
    ``GIE.Race.start,
    ``GIE.Race.advance,
    ``GIE.Race.finish,
    ``GIE.Occurrences.Family.ancestor,
    ``GIE.Lift.Live.ancestor,
    ``GIE.Lift.Batch.ancestor,
    ``GIE.Lift.Stage.ancestor,
    ``GIE.Lift.read_stamp,
    ``GIE.Restriction.SeedQuery.expand_maps,
    ``GIE.Restriction.SeedQuery.inflate,
    ``GIE.Restriction.SeedQuery.run,
    ``GIE.Restriction.of_generator,
    ``GIE.Restriction.Completion.equal_size,
    ``GIE.Restriction.Completion.seed,
    ``GIE.Restriction.Completion.off,
    ``GIE.Restriction.Completion.ordered,
    ``GIE.Restriction.entry_iff,
    ``GIE.Restriction.complement,
    ``GIE.Restriction.entry_test,
    ``GIE.Restriction.expand,
    ``GIE.Lift.Family.encodable,
    ``GIE.Lift.Family.acts,
    ``GIE.Lift.Family.allowed_iff,
    ``GIE.Lift.Scene.colour_at,
    ``GIE.Lift.Expansion.full_arc,
    ``GIE.Lift.Expansion.keeps_color,
    ``GIE.Lift.Expansion.exact_on_full,
    ``GIE.Lift.Scene.plain_domain,
    ``GIE.Lift.Scene.coloured_domain,
    ``GIE.Lift.Scene.plain_matches,
    ``GIE.Lift.Scene.coloured_matches,
    ``GIE.Lift.Family.interpret,
    ``GIE.RestrictionBound.family,
    ``GIE.Restriction.Job.back,
    ``GIE.Restriction.Job.test,
    ``GIE.Restriction.Job.run,
    ``GIE.Restriction.Job.guarded,
    ``GIE.Lift.Expansion.project_word,
    ``GIE.Lift.Expansion.project_service,
    ``GIE.Lift.Expansion.projected_iff,
    ``GIE.Lift.Expansion.projected_small,
    ``GIE.Lift.Expansion.meets,
    ``GIE.Lift.Scene.mark_back,
    ``GIE.Lift.Scene.signature_back,
    ``GIE.Lift.Expansion.honors,
    ``GIE.Lift.Scene.stationary,
    ``GIE.Lift.Expansion.preserves,
    ``GIE.Lift.Expansion.restricts,
    ``GIE.Selection.connected_test,
    ``GIE.Selection.accepts_test,
    ``GIE.Selection.core_known,
    ``GIE.Selection.exists_chosen,
    ``GIE.Selection.same_class,
    ``GIE.Selection.sends,
    ``GIE.Selection.good_map,
    ``GIE.Selection.invariant,
    ``GIE.Selection.good_test,
    ``GIE.Selection.chosen_test,
    ``GIE.Selection.class_mask,
    ``GIE.Selection.whole_seen,
    ``GIE.Selection.ordinary_domain,
    ``GIE.Selection.whole_domain,
    ``GIE.Selection.domain_covers,
    ``GIE.Selection.connected_iff,
    ``GIE.Selection.seeds_map,
    ``GIE.Selection.whole_moves,
    ``GIE.Selection.core_map,
    ``GIE.Selection.pad,
    ``GIE.Selection.interior_domain,
    ``GIE.Selection.included,
    ``GIE.Selection.bare_map,
    ``GIE.Selection.initial_moves,
    ``GIE.Selection.Request.Known.write,
    ``GIE.Selection.Request.read,
    ``GIE.Selection.Request.launch,
    ``GIE.Selection.Request.routine,
    ``GIE.Selection.bare_known,
    ``GIE.Selection.dial_num,
    ``GIE.Selection.pair_grid,
    ``GIE.Selection.arc_grid,
    ``GIE.Selection.initial_visible,
    ``GIE.Selection.domain_mask,
    ``GIE.Selection.Request.covers,
    ``GIE.Selection.unpack,
    ``GIE.Selection.pack,
    ``GIE.Selection.good_iff,
    ``GIE.Selection.exists_word,
    ``GIE.Selection.reached,
    ``GIE.Selection.witness_covers,
    ``GIE.Selection.actual_tuple,
    ``GIE.Selection.witness_num,
    ``GIE.Trees.Settings.read,
    ``GIE.Trees.Settings.Known.write,
    ``GIE.Trees.Settings.Known.lift,
    ``GIE.Trees.Settings.zero,
    ``GIE.Triples.initial_num,
    ``GIE.Triples.freq_num,
    ``GIE.Triples.Probe.lift,
    ``GIE.Triples.Probe.read,
    ``GIE.Triples.earlier,
    ``GIE.Triples.number,
    ``GIE.Triples.update,
    ``GIE.Triples.compute,
    ``GIE.Triples.color,
    ``GIE.Triples.Moved.freq,
    ``GIE.Triples.Moved.key,
    ``GIE.Triples.Moved.next,
    ``GIE.Triples.moved,
    ``GIE.Triples.pair_move,
    ``GIE.Triples.dial_move,
    ``GIE.Triples.bound,
    ``GIE.Triples.ordered,
    ``GIE.Triples.finer,
    ``GIE.Triples.ranked,
    ``GIE.Triples.split_or_done,
    ``GIE.Triples.fixed,
    ``GIE.Triples.series_bound,
    ``GIE.Triples.table_size,
    ``GIE.Triples.count_num,
    ``GIE.Triples.width_num,
    ``GIE.Triples.span_num,
    ``GIE.Triples.At.lift,
    ``GIE.Triples.At.coords,
    ``GIE.Triples.Look.lift,
    ``GIE.Triples.Look.get,
    ``GIE.WL.flag,
    ``GIE.WL.six,
    ``GIE.WL.atomic,
    ``GIE.WL.Agrees.eq,
    ``GIE.WL.Agrees.advance,
    ``GIE.WL.rounds_match,
    ``GIE.WL.final_match,
    ``GIE.WL.pair_order,
    ``GIE.WL.pair_equal,
    ``GIE.WL.paired_domain,
    ``GIE.WL.test,
    ``GIE.WL.chosen,
    ``GIE.WL.halts,
    ``GIE.WL.exists_stop,
    ``GIE.WL.first_stable,
    ``GIE.WL.least,
    ``GIE.WL.cubic,
    ``GIE.WL.after,
    ``GIE.WL.entries,
    ``GIE.WL.key_count,
    ``GIE.WL.at_most,
    ``GIE.WL.in_range,
    ``GIE.WL.growth,
    ``GIE.WL.dense_lt,
    ``GIE.WL.dense_congr,
    ``GIE.WL.step_order,
    ``GIE.WL.pack_bound,
    ``GIE.WL.decode,
    ``GIE.WL.pack_lt,
    ``GIE.WL.tied,
    ``GIE.WL.pivot,
    ``GIE.WL.change_rows,
    ``GIE.WL.wins_iff,
    ``GIE.WL.rows_length,
    ``GIE.WL.rows_iff,
    ``GIE.WL.count_rows,
    ``GIE.WL.occurs,
    ``GIE.WL.update_order,
    ``GIE.WL.refines,
    ``GIE.WL.stationary,
    ``GIE.Lists.Job.read,
    ``GIE.Lists.Job.Visible.write,
    ``GIE.Lists.Job.count,
    ``GIE.Lists.Job.fits_batches,
    ``GIE.Lists.Job.answer,
    ``GIE.Lists.Job.trials,
    ``GIE.Pieces.Query.Visible.count,
    ``GIE.Pieces.Query.Visible.job,
    ``GIE.Pieces.Query.Load.index,
    ``GIE.Pieces.Query.same_batches,
    ``GIE.Cores.Compare.pack,
    ``GIE.Cores.Compare.load,
    ``GIE.Cores.Compare.length,
    ``GIE.Tables.cell_le,
    ``GIE.Tables.send,
    ``GIE.Tables.count,
    ``GIE.Tables.capacity,
    ``GIE.Search.Ask.parse,
    ``GIE.Search.Ask.send,
    ``GIE.Search.Ask.order,
    ``GIE.Search.pin_known,
    ``GIE.Search.choose_num,
    ``GIE.Search.Ask.read_page,
    ``GIE.Search.Ask.count,
    ``GIE.Search.Ask.send_item,
    ``GIE.Search.Ask.pin_le,
    ``GIE.Search.Ask.probe_all,
    ``GIE.Search.Ask.step,
    ``GIE.Search.Ask.length,
    ``GIE.Search.finish_known,
    ``GIE.Search.Ask.print_answer,
    ``GIE.Groups.fix_board,
    ``GIE.Groups.Side.side_le,
    ``GIE.Groups.Side.read,
    ``GIE.Groups.Side.Given.write,
    ``GIE.Groups.Side.count,
    ``GIE.Groups.Side.send,
    ``GIE.Groups.Side.fill,
    ``GIE.Groups.Packet.read,
    ``GIE.Groups.Packet.equal_bit,
    ``GIE.Groups.Packet.active_bit,
    ``GIE.Groups.Packet.send,
    ``GIE.Groups.Packet.value_live,
    ``GIE.Groups.Packet.value_dead,
    ``GIE.Groups.Packet.across_le,
    ``GIE.Groups.Packet.run_with,
    ``GIE.restriction,
    ``GIE.anchors,
    ``GIE.parameters,
    ``GIE.race,
    ``GIE.preliminary,
    ``GIE.compact,
    ``GI.Equivalence.catalog,
    ``GI.Equivalence.exceptional,
    ``GI.Equivalence.listed_of_catalog,
    ``GI.Equivalence.of_classification,
    ``GI.Equivalence.axiomMath,
    ``GI.Equivalence.classification]
  let env ← getEnv
  let checks : List (Name × List Name) := [
    (``GI.Equivalence.catalog,
      [`CFSG.RankThree.PartOne.TCB.catalogBridgeFor_all]),
    (``GI.Equivalence.exceptional,
      [``GI.Equivalence.split, ``GI.Equivalence.twisted, ``GI.Equivalence.suzuki,
       ``GI.Equivalence.Ree.small, ``GI.Equivalence.Ree.large, ``GI.Equivalence.Ree.tits]),
    (``GI.Equivalence.listed_of_catalog,
      [``GI.Equivalence.classical, ``GI.Equivalence.exceptional, ``GI.Equivalence.sporadic]),
    (``GI.Equivalence.of_classification,
      [``GI.Equivalence.catalog, ``GI.Equivalence.listed_of_catalog]),
    (``GI.Equivalence.axiomMath,
      [`CFSG.Certified.classification_finite_simple_groups]),
    (``GI.Equivalence.classification,
      [``GI.Equivalence.of_classification, ``GI.Equivalence.axiomMath]),
    (``GIE.exclusion_of_cfsg,
      [``GIE.exclusion_of_estimates, ``GIE.boundary_estimate, ``GIE.seed_estimate]),
    (``GIE.exclusion,
      [``GIE.exclusion_of_cfsg, ``GI.Equivalence.classification]),
    (``GIE.exclusion_checked,
      [``GIE.exclusion, ``GIE.literal_iff]),
    (``GIE.incidence_of_cfsg,
      [``GIE.Hypergraph.export_program, ``GIE.Hypergraph.readIncidence,
       ``GIE.Hypergraph.incidence_paid]),
    (``GIE.incidence,
      [``GIE.incidence_of_cfsg, ``GI.Equivalence.classification]),
    (``GIE.hypergraph,
      [``GIE.hypergraph_of_cfsg, ``GI.Equivalence.classification]),
    (``GIE.restriction_of_cfsg,
      [``GIE.subsets_service, ``GIE.Restriction.Job.guarded, ``GIE.Lift.Expansion.project_service,
       ``GIE.Lift.Expansion.meets, ``GIE.Lift.Expansion.exact_on_full]),
    (``GIE.Restriction.Job.guarded,
      [``GIE.Restriction.Job.run, ``GI.LogSquared.Feedback.standalone]),
    (``GIE.Restriction.Job.run,
      [``GIE.Restriction.Job.test, ``GIE.Machine.Routine.branch]),
    (``GIE.Lift.Expansion.meets,
      [``GIE.Lift.Expansion.projected_small, ``GIE.Lift.Expansion.projected_iff,
       ``GIE.Lift.Expansion.restricts, ``GIE.Lift.Expansion.complete]),
    (``GIE.Lift.Expansion.exact_on_full,
      [``GIE.Lift.Expansion.keeps_color, ``GIE.Lift.Expansion.full_arc, ``GIE.Lift.Expansion.meets]),
    (``GIE.Lift.Expansion.restricts,
      [``GIE.Lift.Expansion.honors, ``GIE.Lift.Expansion.preserves]),
    (``GIE.Lift.Expansion.honors,
      [``GIE.Lift.Stage.ancestor, ``GIE.Lift.Scene.mark_back, ``GIE.Lift.Scene.signature_back]),
    (``GIE.RestrictionBound.family,
      [``GIE.Lift.Family.interpret]),
    (``GIE.compact_of_cfsg,
      [``GIE.Restriction.SeedQuery.run, ``GIE.Lift.Family.interpret,
       ``GIE.Lift.Expansion.exact_on_full, ``GIE.Restriction.Job.guarded]),
    (``GIE.Restriction.SeedQuery.run,
      [``GIE.Restriction.SeedQuery.inflate, ``GIE.Lift.Expansion.project_service]),
    (``GIE.Restriction.SeedQuery.inflate,
      [``GIE.Restriction.SeedQuery.expand_maps]),
    (``GIE.Restriction.SeedQuery.expand_maps,
      [``GIE.Restriction.expand, ``GIE.Restriction.Completion.ordered]),
    (``GIE.Restriction.expand,
      [``GIE.Restriction.entry_iff, ``GIE.Machine.first_num]),
    (``GIE.anchors_of_cfsg,
      [``GIE.Anchors.Problem.implementation, ``GIE.Anchors.convert, ``GIE.Anchors.Problem.accepts,
       ``GIE.Anchors.Problem.first, ``GIE.Anchors.Problem.second,
       ``GI.LogSquared.Feedback.standalone]),
    (``GIE.AnchorBound.roots,
      [``GIE.Anchors.Roots.spans]),
    (``GIE.Anchors.Problem.implementation,
      [``GIE.Machine.Power.grow, ``GIE.Anchors.Problem.run]),
    (``GIE.Anchors.Pair.send,
      [``GIE.Anchors.Pair.Visible.source_num]),
    (``GIE.Anchors.Pair.Visible.source_num,
      [``GIE.Machine.first_num]),
    (``GIE.Anchors.Pair.exact,
      [``GIE.Anchors.Pair.sound, ``GIE.Anchors.Pair.complete]),
    (``GIE.Anchors.Pair.sound,
      [``GIE.Lift.Expansion.full_arc]),
    (``GIE.WL.rounds_match,
      [``GIE.WL.Agrees.advance, ``GIE.WL.atomic]),
    (``GIE.WL.final_match,
      [``GIE.WL.rounds_match, ``GIE.Triples.fixed, ``GIE.WL.after]),
    (``GIE.WL.chosen,
      [``GIE.WL.pair_order, ``GIE.WL.test, ``GIE.Selection.good_iff]),
    (``GIE.Selection.witness_num,
      [``GIE.Machine.first_num, ``GIE.Selection.class_mask]),
    (``GIE.Selection.Request.launch,
      [``GIE.Selection.witness_num]),
    (``GIE.Selection.Request.covers,
      [``GIE.Selection.witness_covers, ``GIE.Lift.Expansion.complete]),
    (``GIE.Cores.Request.routine,
      [``GIE.Selection.Request.routine]),
    (``GIE.Parameters.valid_iff,
      [``GIE.Parameters.pick_iff, ``GIE.Parameters.expansion_eq]),
    (``GIE.Parameters.test_iff,
      [``GIE.Parameters.root_iff, ``GIE.Parameters.works_iff]),
    (``GIE.Parameters.fallback,
      [``GIE.Parameters.root_iff, ``GIE.Parameters.by_degree]),
    (``GIE.Parameters.successful_test,
      [``GIE.Parameters.test_iff, ``GIE.Parameters.range_test]),
    (``GIE.Parameters.Attempt.test,
      [``GIE.Parameters.successful_test]),
    (``GIE.parameters_of_cfsg,
      [``GIE.Parameters.Attempt.implementation, ``GIE.Anchors.convert,
       ``GIE.Groups.Packet.correct, ``GI.LogSquared.Feedback.standalone]),
    (``GIE.ParameterBound.failed_iff,
      [``GIE.ParameterBound.success, ``GIE.parameter_reply_nonempty, ``GI.RAM.RunsIn.unique]),
    (``GIE.Parameters.Attempt.implementation,
      [``GIE.Parameters.Attempt.implement, ``GIE.Parameters.Attempt.run]),
    (``GIE.Parameters.Attempt.run,
      [``GIE.Parameters.Attempt.using_lists, ``GIE.descent_of_cfsg, ``GIE.port_of_provider]),
    (``GIE.Parameters.Attempt.using_lists,
      [``GIE.Parameters.Attempt.test, ``GIE.Groups.Packet.run_with]),
    (``GIE.Parameters.Attempt.implement,
      [``GIE.Machine.Power.grow, ``GIE.Parameters.Attempt.exponent]),
    (``GIE.preliminary_of_cfsg,
      [``GIE.using_preliminary, ``GIE.port_of_provider]),
    (``GIE.using_preliminary,
      [``GIE.Parameters.Attempt.using_lists, ``GIE.Parameters.Attempt.implement,
       ``GIE.Groups.Packet.correct, ``GI.LogSquared.Feedback.standalone]),
    (``GIE.Groups.Packet.run_with,
      [``GIE.Groups.Side.group, ``GIE.Groups.Packet.compare]),
    (``GIE.Groups.Packet.compare,
      [``GIE.Search.Ask.solve, ``GIE.Groups.Packet.across_le]),
    (``GIE.Groups.Side.group,
      [``GIE.Groups.Side.fill]),
    (``GIE.Search.Ask.solve,
      [``GIE.Search.Ask.build, ``GIE.Search.Ask.check]),
    (``GIE.Search.Ask.probe_all,
      [``GIE.Search.Ask.pin_le, ``GIE.Search.Ask.check]),
    (``GIE.Search.Ask.check,
      [``GIE.Tables.table]),
    (``GIE.Tables.table,
      [``GIE.Tables.advance]),
    (``GIE.Tables.advance,
      [``GIE.Cores.Compare.routine, ``GIE.Tables.cell_le]),
    (``GIE.Cores.Compare.routine,
      [``GIE.Pieces.Query.routine, ``GIE.Cores.Request.routine]),
    (``GIE.Pieces.Query.routine,
      [``GIE.Pieces.Query.trial]),
    (``GIE.Pieces.Query.trial,
      [``GIE.Lists.Job.routine]),
    (``GIE.Lists.Job.routine,
      [``GIE.Lists.Job.trials]),
    (``GIE.Lists.Job.trials,
      [``GIE.Lists.Job.answer]),
    (``GIE.Lists.Job.answer,
      [``GIE.Lists.Job.fits_batches]),
    (``GIE.race_of_cfsg,
      [``GIE.Race.implementation, ``GIE.Race.success, ``GIE.Race.convert,
       ``GIE.Groups.Packet.correct, ``GI.LogSquared.Feedback.standalone]),
    (``GIE.Race.implementation,
      [``GIE.Race.search, ``GIE.Parameters.Attempt.run]),
    (``GIE.Race.search,
      [``GIE.Race.advance, ``GIE.Race.before, ``GIE.Race.finish, ``GIE.Machine.iterate]),
    (``GIE.Race.terminates,
      [``GIE.Parameters.fallback]),
    (``GIE.Race.convert,
      [``GIE.Race.best, ``GIE.Anchors.convert]),
    (``GIE.RaceBound.execution,
      [``GIE.Parameters.fallback, ``GI.RAM.Halts.run_eq, ``GI.RAM.Halts.unique]),
    (``GIE.RaceBound.degree,
      [``GIE.Parameters.fallback]),
    (``GIE.Parameters.saving,
      [``GIE.Parameters.cheaper]),
    (``GIE.Crown.obstruction,
      [``GIE.Crown.copy, ``GIE.Crown.too_large]),
    (``GIE.restriction,
      [``GIE.restriction_of_cfsg, ``GI.Equivalence.classification]),
    (``GIE.compact,
      [``GIE.compact_of_cfsg, ``GI.Equivalence.classification]),
    (``GIE.anchors,
      [``GIE.anchors_of_cfsg, ``GI.Equivalence.classification]),
    (``GIE.parameters,
      [``GIE.parameters_of_cfsg, ``GI.Equivalence.classification]),
    (``GIE.preliminary,
      [``GIE.preliminary_of_cfsg, ``GI.Equivalence.classification]),
    (``GIE.race,
      [``GIE.race_of_cfsg, ``GI.Equivalence.classification])]
  unless auditNames.eraseDups.length == auditNames.length do
    throwError "Duplicate theorem in the global audit"
  for (root, required) in checks do
    unless auditNames.contains root do
      throwError "Proof dependency check outside the global audit: {root}"
    let some (.thmInfo info) := env.find? root
      | throwError "Expected a theorem at {root}"
    let used := info.value.getUsedConstants
    for dep in required do
      unless used.contains dep do
        throwError "Missing direct proof dependency {root} -> {dep}"
      logInfo m!"Proof dependency {root} -> {dep}"
  for root in auditNames do
    let some (.thmInfo _) := (← getEnv).find? root
      | throwError "Expected a theorem at {root}"
    let axs ← collectAxioms root
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected assumption {ax} in {root}"
    logInfo m!"{root} depends on axioms {axs.toList}"
  logInfo m!"Checked {auditNames.length} theorem roots."
