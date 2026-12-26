# Well-foundedness of IBLP

[中文](README.md) | [English](README.en.md)

[![Lean proof verification](https://github.com/EgoFakeFantasy/IBLP-Wellfoundedness/actions/workflows/lean.yml/badge.svg)](https://github.com/EgoFakeFantasy/IBLP-Wellfoundedness/actions/workflows/lean.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

The Lean theorem [IBLP.i3_wellFoundedAtRoot](IBLP/WellFoundedness.lean) formalizes Theorem 1.1 of `IBLP_wellfoundedness_zh.pdf`, **`I3 → Acc Child root`**. The [completion report](COMPLETION_REPORT.zh.md) documents the full build, independent type check and transitive axiom audit.

`Child` uses the original expansion algorithm with a six-row root and the empty list as zero. The proof retains full-tail copying, the q staircase, the native middle-row exception, the frozen queue after normalization and filtering, and the original I3 hypothesis. See the [specification](SPEC_LOCK.md) and [milestones](WORK_ITEMS.md).

## Results and proof map

The [Lean 4.37.1 verification record](verification/current-result.json) covers 433 submodules and the `IBLP` entry point. The axiom audit covers 5,137 declarations in the `IBLP` namespace, including 187 private declarations and 3,939 theorems. Independent verification selects theorems by defining module and exports 4,013 of them across all namespaces. The main theorem, accessibility of every reachable pattern and exclusion of infinite branches depend only on `propext`, `Classical.choice` and `Quot.sound`. The script `scripts/check_sources.py` verifies 436 Lean sources byte for byte.

The initial audit of 5,037 declarations, 180 private declarations and 3,846 theorems is archived under `verification/stage9-final-*`.

| Module | Result |
|---|---|
| `IBLP/Syntax.lean` | Rows, patterns, p/e/q, proper marks, saturation and root legality |
| `IBLP/Pointers.lean` | List bounds for direct and reverse access, decreasing p/q and positive e |
| `IBLP/Trace.lean` | Exact and unique p transport and `traceFrom_iff` |
| `IBLP/Operations.lean` | Full-tail copying, three mark filters, q staircase, native exception, frozen scan and the first root expansion at parameter 1 |
| `IBLP/NativeTermination.lean` | Termination within e+1 steps, origin bounds and strict decrease |
| `IBLP/ScanTermination.lean` | Insertion lengths, frozen length invariance, one old row consumed per event and `scan_iff` |
| `IBLP/Rank/I3.lean` | I3 as a nontrivial self-embedding, critical point, powers and application |
| `IBLP/Rank/Restriction.lean` | Relativization and elementary restriction to smaller ranks including successors |
| `IBLP/Rank/BoundedGraph.lean` | Actual functional graphs, relative elementarity, map recovery and successor-rank edges |
| `IBLP/Rank/WeakAction.lean` | Canonical truncation, overlap, domain values, rank bounds and restriction |
| `IBLP/Rank/{Between,HierarchyGraph,BoundedHierarchy}.lean` | Ordinal action between ranks, successor endpoints and hierarchy preservation |
| `IBLP/Rank/{WeakTruncation,WordAction,WordRestriction,PrefixBounds}.lean` | Equations (3.6)–(3.10), commuting truncations, nonempty words, natural bounds, simultaneous restriction and prefix minima |
| `IBLP/Rank/{WeakAgreement,WeakEdges}.lean` | Equation (3.11), restricted versus full inputs, composition, restriction and ordinal readout |
| `IBLP/Model/{TransitiveClass,Formula,Stage,Schemas}.lean` | Transitive classes, rank segments, formula semantics, elementary stages and transport |
| `IBLP/Model/{Intersection,Powerset,Separation,Ordinals,Pair,Graph}.lean` | Internal powersets, Separation, intersection, pairing, ordinals and function graphs |
| `IBLP/Model/{HierarchyRec,UniverseHierarchy,HierarchyExistence,Hierarchy}.lean` | Internal hierarchy recursion, exact membership by rank and exact stage ranks |
| `IBLP/Model/{HierarchyAlgebra,HierarchySequence}.lean` | Successor and limit levels, truncation closure, recursive values and limit bounds |
| `IBLP/Model/Replacement.lean` | Graph selection, Collection, Strong Collection and unique-value Replacement for finite formulas |
| `IBLP/Model/{Relativization,BoundedGraph,RankBridge}.lean` | Relativization, elementary map recovery and language isomorphisms for internal rank segments |
| `IBLP/Model/{HierarchyImage,SuccessorImage,InternalGraphImage}.lean` | Preservation of internal levels, successors and full successor graphs without extra endpoint equations |
| `IBLP/Model/{BoundedMap,BoundedHierarchy,BoundedHierarchyLevels,RankHierarchySequence}.lean` | Ordinal action, endpoints and hierarchy preservation for internal bounded maps |
| `IBLP/Model/{InternalWeakAction,InternalRho,InternalWeakTruncation,InternalRestrictionAlgebra}.lean` | Weak action, commuting truncations and restrictions in the finite word algebra |
| `IBLP/Model/{SetRestriction,BoundedRestriction,BoundedComposition}.lean` | Elementary restrictions to smaller successor ranks and compatible composition |
| `IBLP/Model/{DefinableGraph,GraphOperations,GraphElementaryOperations}.lean` | Finite definitions of restriction and composition graphs in M preserving elementarity |
| `IBLP/Model/Inaccessible*.lean` | Internal inaccessibility, powerset semantics, endpoint absoluteness and image preservation |
| `IBLP/Realization/{TraceWord,TraceGeometry,FiniteTraceRows}.lean` | Traces without final points, p/e geometry, natural bounds and finite row extensions |
| `IBLP/Realization/{InternalTrace,InternalTraceGraph,MarkCertificate}.lean` | History words, internal graphs, inaccessible bounds, carrier rows and weak mark conditions |
| `IBLP/Realization/{BoundedMapGraph,RestrictedGraph,RootInaccessible,InitialGraph}.lean` | Graph identification, internal restrictions and internalization of the original I3 root graph |
| `IBLP/Realization/{RowGeometry,BoundedRealization,RootRealization,RealizedMark}.lean` | Finite realization, step edges, root certificate, exact marked words and all carrier bounds |
| `IBLP/Model/{FiniteSets,FiniteGraph,CountableUnion,CountableImage}.lean` | Finite and countable sets and graphs, membership, rank bounds and elementary transport |
| `IBLP/Encoding/{FiniteSyntax,FiniteImage,RealizationCode,RealizationImage}.lean` | Injective set codes for patterns and realizations, internal existence and preservation under images |
| `IBLP/Model/{GraphCriticalPoint,WeakAgreementFormula,WeakAgreementImage}.lean` | Finite formulas for critical points and weak agreement, semantics and elementary transport |
| `IBLP/Realization/{InitialCriticalPoint,MarkCertificateFormula,MarkFormula,FiniteDataImage}.lean` | Root critical point, weak certificates for exact histories and images of finite point and row data |
| `IBLP/Model/SetSatisfaction*.lean`, `SetAssignmentDecoding.lean`, `SetTupleDecoding.lean`, `SetCodedAssignment.lean` | Internal satisfaction sets, a finite recursive formula, support, uniqueness, image preservation and a finite GraphElementary formula |
| `IBLP/Model/{SetSyntaxBooks,SetSyntaxBooksImage}.lean` | Six syntax tables, rank bounds and invariance under elementary images |
| `IBLP/Extender/Collapse.lean` | Collapse of a well-founded extensional set-like relation, injectivity, membership, transitivity and uniqueness |
| `IBLP/Model/{BooleanOperations,Preimage,PairCoordinate}.lean` | Finite absolute definitions of difference, inverse images and totalized coordinates |
| `IBLP/Extender/{DerivedMeasure,DerivedSystem}.lean` | Internal rank-seed measures, set functions and ultrafilter laws on internal subsets |
| `IBLP/Extender/{Projection,PairProjection,ProjectionComposition,FiniteSeeds}.lean` | Bounded index graphs, inverse images, projections, composition and common finite seeds |
| `IBLP/Extender/{TupleDomains,TupleMeasure,TupleSystem}.lean` | Finite products, internal measures of (4.2), rank bounds and one internal system for all finite arities |
| `IBLP/Model/{GraphEvaluation,GraphWitness}.lean`, `IBLP/Extender/{Representative,FormulaTest,Witness}.lean` | Representative graphs, formula test sets, internal witnesses and quantifier laws |
| `IBLP/Extender/{RepresentativeEquality,UltrapowerAt,UltrapowerFormula}.lean` | Fixed-seed quotient, representative independence and Łoś's theorem for all native first-order formulas |
| `IBLP/Extender/{ConstantRepresentative,UltrapowerEmbedding,FormulaPullback,UltrapowerTransition,UltrapowerCoherence}.lean` | Constant embeddings, pullbacks, elementary transitions, composition and common components |
| `IBLP/Extender/{IndexAgreement,CommonRefinement,GlobalTruth,GlobalRelation,GlobalQuantifiers,Ultrapower,GlobalLos,GlobalEmbedding,GlobalExtensionality}.lean` | Independence of common refinement, global quotient, Łoś's theorem, commuting embeddings and extensionality |
| `IBLP/Model/{CountableRankBound,GraphRead,CountableRelation,RelationSections}.lean`, `IBLP/Extender/{NaturalTests,ReadIndex,CountableSeeds,CountableTests,WellFounded}.lean` | Countable common seeds, low-rank tests, external countable completeness and external well-foundedness |
| `IBLP/Extender/{BoundedRepresentative,SetLike,CollapsedModel,CollapsedLos}.lean` | Truncated representatives, predecessor bounds, transitive collapse, language isomorphism and elementary embedding |
| `IBLP/Model/{ElementaryNaturals,SequenceGraphExact}.lean`, `IBLP/Extender/{SequenceRepresentative,CountablyClosed}.lean` | Internal merging of countable representatives, sequence graphs, external countable closure of N and the next stage |
| `IBLP/Rank/RootOwners.lean` | All step edges and critical points for the six owners |
| `IBLP/Rank/RootGraphs.lean` | Six bounded root graphs from I3 alone, strictly increasing θ, initial cardinals and inaccessibility |
| `IBLP/Model/{UniformDefinability,UniformQuantifiers,UniformAtoms,HierarchyValueFormula,RankGraphFormula,UniformGraphOperations}.lean` | Finite formulas for quantification, internal ranks and entire elementary graphs, with elementary reflection |
| `IBLP/Realization/{RowDataFormula,GraphWordFormula,TraceCertificateFormula,MarkPayloadFormula,CompletePayloadFormula,RealizationBelowFormula}.lean` | Finite existence formula for realizations and bidirectional decoding of data, exact traces, natural tops and weak certificates |
| `IBLP/Realization/{MinimalBadTop,BelowFormulaReflection}.lean` | Minimal external bad top and reflection for a fixed child, yielding accessibility of every complete realization |
| `IBLP/Goal.lean`, `IBLP/WellFoundedness.lean` | Main statement, accessibility of all reachable patterns and exclusion of infinite branches |

Finite operations retain their `Option` interface. Under I3, `Reachable.expand_total` supplies an output for every reachable nonzero pattern and every parameter. The proof establishes closure of saturated realizations under copying and frozen scans, totality of the native procedure and strict decrease of image tops.

For each fixed finite pattern a finite formula expresses existence of a complete realization. Choose an externally minimal bad realization top in the source model and an actual bad child. Reflect existence of a realization of that fixed child below the image top back to the source. The strict comparison contradicts minimality without encoding all patterns and external badness in a uniform object-language predicate.

## Realizing the six-row root

Let θ be the critical sequence of j and `g_s = Apply(j^s,j)`. Rows 1–6 use `j, j, j ∘ j, g₂, g₂ ∘ g₂, g₄`. Restrict each owner to `V_(θ_e(r)+1)` with target `V_(θ_(r+1)+1)`. The resulting set graphs share an ambient rank. Elementarity covers every first-order formula on the actual structures. Subsequent graphs need no global owner.

## Verification

Install [Lean/Elan](https://github.com/leanprover/elan). `lean-toolchain` pins Lean v4.37.1 and `lake-manifest.json` pins public Git dependencies. No sibling checkout is needed.

```sh
git clone https://github.com/EgoFakeFantasy/IBLP-Wellfoundedness.git
cd IBLP-Wellfoundedness
lake exe cache get
lake build
lake env lean --trust=0 CheckMilestones.lean
lake env lean --trust=0 Audit.lean
python3 scripts/replay.py IBLP
```

The final command replays every IBLP module with `leanchecker` and checks the exported theorems and their dependencies with Lean4Lean.

Compare the published source record byte for byte.

```sh
python3 scripts/check_sources.py
```

PowerShell 7 also supports the full check.

```powershell
.\verify.ps1
```

The script verifies root import coverage, rechecks sources, builds, type-checks milestones, audits axioms and scans for forbidden constructs. It saves hashes in `verification/result.json` and three logs alongside it.

The original final build completed 1,928 jobs. `CheckMilestones.lean` independently checks the expanded main type and prints transitive dependencies. `Audit.lean` covers all constants originally in namespace `IBLP`, including private helpers and definitions. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. See `verification/stage9-final-result.json` for timestamps, revisions, counts and hashes, and `SPEC_LOCK.md` for the specification.

## Dependencies and license

See [DEPENDENCIES.md](DEPENDENCIES.md), `dependency-lock.json`, [NOTICE.md](NOTICE.md) and the [original plan](docs/FORMALIZATION_PLAN.zh.md). GitHub Actions runs source comparison, a clean checkout build, type checks and audits, and archives the logs.

Apache License 2.0 applies. See [LICENSE](LICENSE) and [NOTICE](NOTICE). FullMarkedBLP retains its original license and credits. Dependencies retain their own terms.
