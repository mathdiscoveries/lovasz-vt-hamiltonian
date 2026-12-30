/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LovaszVT

/-!
# Kernel Type and Axiom Verification Audit for `LovaszVT`

Generated and checked by AI systems.

Runs `378` explicit axiom queries (`#check` and `#print axioms`) over a selected set of
declarations — including all `49` Comparator theorems — across the eight implementation
modules of `LovaszVT` (`Defs`, `Basic`, `Menger`, `LongestCycleLaw`, `CubicTruncation`,
`CliqueReplacement`, `NonCayleyExtremals`, `Hardening`), confirming that every queried
declaration compiles cleanly and depends ONLY on Lean 4's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) — NEVER `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
or any custom axiom. Unqueried public declarations (such as `LovaszVT.Vis15.b0`) and the
separately compiled `129`-theorem sanity suite (`LovaszVT/Sanity.lean`) lie outside this
`378`-query list.
-/

-- 1. Core SimpleGraph Definitions, Cycles, Circumference, & Automorphism Lemmas (`Basic.lean` 41 + `Defs.lean` 11 = 52 queries)
#check @LovaszVT.IsVertexTransitive
#check @LovaszVT.IsKRegular
#check @LovaszVT.IsCubic
#check @LovaszVT.IsSimpleCycle
#check @LovaszVT.IsSimplePath
#check @LovaszVT.HasCycleOfLength
#check @LovaszVT.HasPathOfLength
#check @LovaszVT.circumference
#check @LovaszVT.longestPathOrder
#check @LovaszVT.IsHamiltonian
#check @LovaszVT.IsTraceable
#check @LovaszVT.isKRegular_iff_isRegularOfDegree
#check @LovaszVT.degree_map_iso
#check @LovaszVT.IsVertexTransitive.degree_eq
#check @LovaszVT.IsVertexTransitive.exists_isKRegular
#check @LovaszVT.IsSimpleCycle.toSimplePath
#check @LovaszVT.IsSimplePath.length_le_card
#check @LovaszVT.IsSimpleCycle.length_le_card
#check @LovaszVT.IsSimpleCycle.map_iso
#check @LovaszVT.IsSimplePath.map_iso
#check @LovaszVT.IsSimpleCycle.mono
#check @LovaszVT.IsSimplePath.mono
#check @LovaszVT.IsSimpleCycle.rotate
#check @LovaszVT.IsSimplePath.reverse
#check @LovaszVT.IsSimpleCycle.reverse
#check @LovaszVT.IsSimplePath.take
#check @LovaszVT.IsSimplePath.drop
#check @LovaszVT.circumference_le_card
#check @LovaszVT.HasCycleOfLength.le_circumference
#check @LovaszVT.IsSimpleCycle.length_le_circumference
#check @LovaszVT.circumference_le_iff
#check @LovaszVT.hasCycleOfLength_circumference
#check @LovaszVT.three_le_circumference_of_pos
#check @LovaszVT.isHamiltonian_iff_circumference_eq_card
#check @LovaszVT.longestPathOrder_le_card
#check @LovaszVT.HasPathOfLength.le_longestPathOrder
#check @LovaszVT.IsSimplePath.length_le_longestPathOrder
#check @LovaszVT.longestPathOrder_le_iff
#check @LovaszVT.one_le_longestPathOrder
#check @LovaszVT.hasPathOfLength_longestPathOrder
#check @LovaszVT.circumference_le_longestPathOrder
#check @LovaszVT.isTraceable_iff_longestPathOrder_eq_card
#check @LovaszVT.listToWalk
#check @LovaszVT.listToWalk_support
#check @LovaszVT.IsSimplePath.exists_walk_isPath
#check @LovaszVT.IsSimplePath.reachable_induce
#check @LovaszVT.Walk.IsPath.toSimplePath
#check @LovaszVT.IsSimpleCycle.reachable_compl_of_inter_le_one
#check @LovaszVT.exists_simpleCycle_of_min_degree_ge_two
#check @LovaszVT.three_le_circumference_of_min_degree_ge_two
#check @LovaszVT.IsVertexTransitive.two_le_degree_of_connected
#check @LovaszVT.isHamiltonian_of_connected_two_regular

-- 2. First-Principles Diestel Menger Vertex-Transversal Theorem (`Menger.lean` 11 + `Defs.lean` 2 = 13 queries)
#check @LovaszVT.IsABPath
#check @LovaszVT.IsABSeparator
#check @LovaszVT.IsABPath.mono
#check @LovaszVT.IsABPath.reverse
#check @LovaszVT.exists_isABPath_of_walk
#check @LovaszVT.IsABSeparator.hits_walk
#check @LovaszVT.IsABPath.exists_minimal_subpath
#check @LovaszVT.contractEdge
#check @LovaszVT.contractProj
#check @LovaszVT.contractProj_adj_or_eq
#check @LovaszVT.contractProj_walk_exists
#check @LovaszVT.uncontract_abPath
#check @LovaszVT.menger_vertex_transversal

-- 3. Prong 1: Watkins 3-Connectivity, DeVos Rerouting, Lemmas 1.1–1.4, & Theorem 1A (`LongestCycleLaw.lean` 35 + `Defs.lean` 9 = 44 queries)
#check @LovaszVT.autSubtypeEquiv
#check @LovaszVT.instFintypeAut
#check @LovaszVT.transitive_hitting_sum
#check @LovaszVT.transitive_hitting_card_mul_ge
#check @LovaszVT.exists_aut_inter_card_ge
#check @LovaszVT.IsKVertexConnected
#check @LovaszVT.extN
#check @LovaszVT.mem_extN
#check @LovaszVT.extN_image_iso
#check @LovaszVT.not_reachable_across_extN
#check @LovaszVT.preconnected_induce_compl_image
#check @LovaszVT.vt_two_connected
#check @LovaszVT.vt_three_connected
#check @LovaszVT.isSimpleCycle_append_two
#check @LovaszVT.no_path_between_same_endpoint_segments_oriented
#check @LovaszVT.no_two_paths_same_segment_oriented
#check @LovaszVT.exists_cycle_segment_of_mem_sdiff
#check @LovaszVT.segPair
#check @LovaszVT.two_longest_cycles_inter_ge_three
#check @LovaszVT.sElem
#check @LovaszVT.sElem_three
#check @LovaszVT.sElem_four
#check @LovaszVT.sElem_ge_five
#check @LovaszVT.offDiagPairs
#check @LovaszVT.card_offDiagPairs
#check @LovaszVT.forbidden_diag_product_bound
#check @LovaszVT.cycle_segment_endpoints_card_le
#check @LovaszVT.same_segment_of_segPair_eq
#check @LovaszVT.exists_refined_separator_hit_ge_two
#check @LovaszVT.ceilSqrt
#check @LovaszVT.ceilDiv
#check @LovaszVT.le_ceilSqrt_iff
#check @LovaszVT.le_ceilDiv_iff
#check @LovaszVT.babaiBound
#check @LovaszVT.newCand
#check @LovaszVT.devosCand
#check @LovaszVT.bNew
#check @LovaszVT.bDevos
#check @LovaszVT.five_n3_le_three_t5_of_k_bounds
#check @LovaszVT.theorem1A_unique_equality_1125
#check @LovaszVT.bNew_le_self
#check @LovaszVT.bNew_le_newCand
#check @LovaszVT.theorem1A_universal_3c5_ge_5n3
#check @LovaszVT.theorem1A_babai_crossover_64

-- 4. Prong 2A: Exact Cubic Triangle-Truncation Law c(T(G)) = 3 c(G) & lp_V(T(G)) = 3 lp_V(G) (`CubicTruncation.lean` 31 + `Defs.lean` 3 = 34 queries)
#check @LovaszVT.CliqueReplacement
#check @LovaszVT.TriangleTruncation
#check @LovaszVT.instDecidableRelCliqueReplacement
#check @LovaszVT.dartFiber
#check @LovaszVT.mem_dartFiber
#check @LovaszVT.card_dartFiber
#check @LovaszVT.card_dart_eq_sum_degree
#check @LovaszVT.card_dart_of_isKRegular
#check @LovaszVT.isKRegular_cliqueReplacement
#check @LovaszVT.cliqueReplacement_eq_symm_of_fst_ne
#check @LovaszVT.adj_fst_of_cliqueReplacement_adj
#check @LovaszVT.consDartRun
#check @LovaszVT.dartRuns
#check @LovaszVT.consDartRun_flatten
#check @LovaszVT.dartRuns_flatten
#check @LovaszVT.dartRuns_ne_nil_of_mem
#check @LovaszVT.dartRuns_const_fst
#check @LovaszVT.dartRunVerts
#check @LovaszVT.dartRunVerts_length
#check @LovaszVT.dartRunVerts_getElem
#check @LovaszVT.dartRuns_adj_fst_ne
#check @LovaszVT.flatten_getElem_of_runs
#check @LovaszVT.dartRuns_offset_step
#check @LovaszVT.dartRuns_boundary_adj_in_path
#check @LovaszVT.dartRuns_interior_length_ge_two
#check @LovaszVT.dartRuns_cycle_length_ge_two
#check @LovaszVT.cubic_truncation_cycle_lift
#check @LovaszVT.cubic_truncation_cycle_proj
#check @LovaszVT.cubic_truncation_circumference_eq_three_mul
#check @LovaszVT.cubic_truncation_isHamiltonian_iff
#check @LovaszVT.cubic_truncation_path_lift
#check @LovaszVT.cubic_truncation_path_proj
#check @LovaszVT.cubic_truncation_longestPathOrder_eq_three_mul
#check @LovaszVT.cubic_truncation_isTraceable_iff

-- 5. Prong 2B: Supereulerian Equivalence, Harary–Nash-Williams, Mader, Nash-Williams–Tutte, & Jaeger (`CliqueReplacement.lean` 19 + `Defs.lean` 4 = 23 queries)
#check @LovaszVT.AllEvenDegree
#check @LovaszVT.IsSupereulerian
#check @LovaszVT.allEvenDegree_iff
#check @LovaszVT.exists_nonnil_closed_trail_at
#check @LovaszVT.exists_eulerian_circuit
#check @LovaszVT.cliqueReplacement_hamiltonian_iff_supereulerian
#check @LovaszVT.cliqueReplacement_even_regular_hamiltonian
#check @LovaszVT.edgeBoundary
#check @LovaszVT.IsKEdgeCutConnected
#check @LovaszVT.mem_edgeBoundary_mk
#check @LovaszVT.edgeBoundary_compl
#check @LovaszVT.edgeBoundary_singleton
#check @LovaszVT.edgeBoundary_image_iso
#check @LovaszVT.edgeBoundary_submodular
#check @LovaszVT.sum_sdiff_neighbors_eq_edgeBoundary
#check @LovaszVT.mader_vt_edge_connectivity
#check @LovaszVT.OnFundPath
#check @LovaszVT.reachable_deleteEdges_of_not_onFundPath
#check @LovaszVT.acyclic_chordless_swap
#check @LovaszVT.card_edgeFinset_acyclic_eq
#check @LovaszVT.exists_two_edge_disjoint_spanning_trees
#check @LovaszVT.jaeger_supereulerian_of_two_spanning_trees
#check @LovaszVT.vt_deg_ge_four_cliqueReplacement_hamiltonian

-- 6. Prong 2C & Prong 3: Generalized Petersen Collision, Petersen, Non-Cayley Obstructions, LinePetersen (160 Undirected Hamiltonian Cycles), Coxeter, G17, & B14 (`NonCayleyExtremals.lean` 83 + `Defs.lean` 17 = 100 queries)
#check @LovaszVT.gpAdjBool
#check @LovaszVT.gpAdjBool_symm
#check @LovaszVT.gpAdjBool_irrefl
#check @LovaszVT.GenPetersen
#check @LovaszVT.instDecidableRelGenPetersen
#check @LovaszVT.gpAdjBool_outer_outer
#check @LovaszVT.gpAdjBool_outer_inner
#check @LovaszVT.gpAdjBool_inner_outer
#check @LovaszVT.gpAdjBool_inner_inner
#check @LovaszVT.genPetersen_isCubic
#check @LovaszVT.genPetersen_alspach_iso
#check @LovaszVT.gp_fgw_alspach_arithmetic_collision
#check @LovaszVT.Petersen
#check @LovaszVT.petersen_isCubic
#check @LovaszVT.petersenAutFn
#check @LovaszVT.petersenAutFn_inj
#check @LovaszVT.petersenAutFn_adj
#check @LovaszVT.petersenAutFn_zero
#check @LovaszVT.petersenAut
#check @LovaszVT.petersen_isVertexTransitive
#check @LovaszVT.petersen_connected
#check @LovaszVT.petersen_girth_five
#check @LovaszVT.petersen_not_hamiltonian
#check @LovaszVT.petersen_circumference_eq_nine
#check @LovaszVT.petersen_longestPathOrder_eq_ten
#check @LovaszVT.truncPetersen_invariants
#check @LovaszVT.s5_involution_fixes_pair
#check @LovaszVT.s5_no_regular_subgroup_order_10
#check @LovaszVT.s5_no_subgroup_order_30
#check @LovaszVT.group336_no_subgroup_order_28_or_84
#check @LovaszVT.petersenEdgeList
#check @LovaszVT.lpAdjBool
#check @LovaszVT.lpAdjBool_symm
#check @LovaszVT.lpAdjBool_irrefl
#check @LovaszVT.LinePetersen
#check @LovaszVT.instDecidableRelLinePetersen
#check @LovaszVT.linePetersen_isKRegular_four
#check @LovaszVT.lpAutFn
#check @LovaszVT.lpAutFn_inj
#check @LovaszVT.lpAutFn_adj
#check @LovaszVT.lpAutFn_zero
#check @LovaszVT.lpAut
#check @LovaszVT.linePetersen_isVertexTransitive
#check @LovaszVT.lpHamCycle
#check @LovaszVT.linePetersen_isHamiltonian
#check @LovaszVT.linePetersen_circumference_eq_15
#check @LovaszVT.linePetersen_connected
#check @LovaszVT.lpHamPathFromZero
#check @LovaszVT.linePetersen_hamilton_connected
#check @LovaszVT.lpNbrs
#check @LovaszVT.lpNbrs_nodup
#check @LovaszVT.mem_lpNbrs_iff
#check @LovaszVT.Vis15
#check @LovaszVT.Vis15.get
#check @LovaszVT.Vis15.set
#check @LovaszVT.visEmpty
#check @LovaszVT.Vis15.get_empty
#check @LovaszVT.Vis15.get_set_self
#check @LovaszVT.Vis15.get_set_ne
#check @LovaszVT.lpDfs
#check @LovaszVT.lpDfs_head?
#check @LovaszVT.lpDfs_nodup
#check @LovaszVT.mem_lpDfs_iff
#check @LovaszVT.IsCanonicalLPHamCycle
#check @LovaszVT.IsLPHamCyclePair
#check @LovaszVT.isLPHamCyclePair_iff_mem_dfs
#check @LovaszVT.lpStabFn
#check @LovaszVT.lpStabFn_inj
#check @LovaszVT.lpStabFn_adj
#check @LovaszVT.lpStabFn_zero
#check @LovaszVT.lpStab
#check @LovaszVT.isLPHamCyclePair_map_stab
#check @LovaszVT.lpPaths12
#check @LovaszVT.lpPaths13
#check @LovaszVT.lpPaths12_length
#check @LovaszVT.lpPaths13_length
#check @LovaszVT.lpCanonicalHamCycles
#check @LovaszVT.lpCycleEdgeFinset
#check @LovaszVT.linePetersen_hamCycle_count_eq_160
#check @LovaszVT.coxeterAdjBool
#check @LovaszVT.coxeterAdjBool_symm
#check @LovaszVT.coxeterAdjBool_irrefl
#check @LovaszVT.Coxeter
#check @LovaszVT.instDecidableRelCoxeter
#check @LovaszVT.coxeter_isCubic
#check @LovaszVT.coxeterCycle27
#check @LovaszVT.coxeterPath28
#check @LovaszVT.coxeter_and_truncCoxeter_invariants
#check @LovaszVT.g17AdjBool
#check @LovaszVT.g17AdjBool_symm
#check @LovaszVT.g17AdjBool_irrefl
#check @LovaszVT.G17
#check @LovaszVT.instDecidableRelG17
#check @LovaszVT.g17_heals_under_cliqueReplacement
#check @LovaszVT.b14AdjBool
#check @LovaszVT.b14AdjBool_symm
#check @LovaszVT.b14AdjBool_irrefl
#check @LovaszVT.B14
#check @LovaszVT.instDecidableRelB14
#check @LovaszVT.b14_bridged_not_hamiltonian

-- 7. New Hardening & Support Declarations (`Hardening.lean` 95 + `Defs.lean` 7 + `NonCayleyExtremals.lean` 5 + `Basic.lean` 4 + `LongestCycleLaw.lean` 1 = 112 queries)
#check @LovaszVT.AutGroup
#check @LovaszVT.IsArcTransitive
#check @LovaszVT.IsCayleyGraph
#check @LovaszVT.cycleEdgeFinset
#check @LovaszVT.IsCayleyGraph.exists_subgroup_card_eq
#check @LovaszVT.path_blocks_le_inter_cut_card_add_one
#check @LovaszVT.path_blocks_le_cut_card_add_one
#check @LovaszVT.cycle_blocks_le_cut_card
#check @LovaszVT.theorem1A_devos_crossover_445
#check @LovaszVT.genPetersen_adj_iff
#check @LovaszVT.linePetersen_adj_iff
#check @LovaszVT.coxeter_adj_iff
#check @LovaszVT.g17_adj_iff
#check @LovaszVT.b14_adj_iff
#check @LovaszVT.cliqueReplacement_same_fiber_iff_common_neighbor
#check @LovaszVT.cliqueReplacement_aut_preserves_fst
#check @LovaszVT.cliqueReplacement_aut_map_symm
#check @LovaszVT.cliqueReplacementLiftDart
#check @LovaszVT.cliqueReplacementLiftAut
#check @LovaszVT.cliqueReplacementAutEquiv
#check @LovaszVT.cliqueReplacementAutEquiv_symm_eq
#check @LovaszVT.cliqueReplacement_aut_equiv
#check @LovaszVT.cliqueReplacement_isVertexTransitive_iff_isArcTransitive
#check @LovaszVT.cliqueReplacement_not_cayley_of_no_subgroup
#check @LovaszVT.g17Lobe
#check @LovaszVT.g17Cycle12
#check @LovaszVT.g17_not_hamiltonian
#check @LovaszVT.g17_circumference_eq_12
#check @LovaszVT.g17_nonhamiltonian_heals_under_cliqueReplacement
#check @LovaszVT.g26AdjBool
#check @LovaszVT.g26AdjBool_symm
#check @LovaszVT.g26AdjBool_irrefl
#check @LovaszVT.G26
#check @LovaszVT.instDecidableRelG26
#check @LovaszVT.g26_adj_iff
#check @LovaszVT.g26MatchBool
#check @LovaszVT.H26
#check @LovaszVT.instDecidableRelH26
#check @LovaszVT.g26Lobe
#check @LovaszVT.g26_not_traceable
#check @LovaszVT.h26_connected
#check @LovaszVT.g26_nontraceable_heals_under_cliqueReplacement
#check @LovaszVT.coxShiftFn
#check @LovaszVT.coxShiftFn_inj
#check @LovaszVT.coxShiftFn_adj
#check @LovaszVT.coxShiftIso
#check @LovaszVT.coxScaleFn
#check @LovaszVT.coxScaleFn_inj
#check @LovaszVT.coxScaleFn_adj
#check @LovaszVT.coxScaleIso
#check @LovaszVT.coxMiss
#check @LovaszVT.coxRingVert
#check @LovaszVT.coxRingNode
#check @LovaszVT.coxRingStart
#check @LovaszVT.coxRingEdge
#check @LovaszVT.coxRingValid
#check @LovaszVT.coxTwoFactorValid
#check @LovaszVT.coxTwoFactorAdj
#check @LovaszVT.coxCut
#check @LovaszVT.coxCut_valid
#check @LovaszVT.coxRingNode_nbrs
#check @LovaszVT.coxRingNode_mod7
#check @LovaszVT.coxRingVert_mod7
#check @LovaszVT.coxRingNode_three_distinct
#check @LovaszVT.coxHub_nbrs
#check @LovaszVT.coxRingNode_bijective
#check @LovaszVT.coxeter_not_hamiltonian
#check @LovaszVT.coxeter_circumference_eq_27
#check @LovaszVT.coxeter_and_truncCoxeter_exact
#check @LovaszVT.petersenStar
#check @LovaszVT.petersenPair
#check @LovaszVT.petersenStar_card
#check @LovaszVT.petersenStar_indep
#check @LovaszVT.petersenStar_inj
#check @LovaszVT.petersenPair_card
#check @LovaszVT.petersenPair_inj
#check @LovaszVT.petersen_quad_is_star
#check @LovaszVT.petersen_indep4_eq_star
#check @LovaszVT.petersen_aut_image_star
#check @LovaszVT.petersenStarMap
#check @LovaszVT.petersenStarMap_spec
#check @LovaszVT.petersenStarMap_mul
#check @LovaszVT.petersenStarMap_one
#check @LovaszVT.petersenAutToS5
#check @LovaszVT.petersenAutToS5_star
#check @LovaszVT.petersenAutToS5_pair
#check @LovaszVT.petersenAutToS5_injective
#check @LovaszVT.petersen_not_cayley
#check @LovaszVT.truncPetersen_not_cayley
#check @LovaszVT.coxTrans28Fn
#check @LovaszVT.coxStab12Fn
#check @LovaszVT.coxTrans28Fn_inj
#check @LovaszVT.coxTrans28Fn_adj
#check @LovaszVT.coxTrans28Fn_21
#check @LovaszVT.coxStab12Fn_inj
#check @LovaszVT.coxStab12Fn_adj
#check @LovaszVT.coxStab12Fn_21
#check @LovaszVT.coxStab12Fn_triple_inj
#check @LovaszVT.coxTrans28Aut
#check @LovaszVT.coxStab12Aut
#check @LovaszVT.coxeter_isVertexTransitive
#check @LovaszVT.coxeter_connected
#check @LovaszVT.coxeter_aut_rigidity
#check @LovaszVT.coxeter_aut_card_eq_336
#check @LovaszVT.coxShiftAut
#check @LovaszVT.coxScaleAut
#check @LovaszVT.coxeter_sylow7_normalizer_card_eq_42
#check @LovaszVT.coxeter_not_cayley
#check @LovaszVT.truncCoxeter_not_cayley
#check @LovaszVT.sporadics_not_cayley
#check @LovaszVT.genPetersen_alspach_iso_exists
#check @LovaszVT.linePetersen_undirected_hamCycle_card_eq_160

-- Explicit axiom verification across 378 queried public declarations (including all 49 Comparator
-- theorems across the eight implementation modules; omits unqueried public declarations such as
-- `LovaszVT.Vis15.b0` and the separately compiled `LovaszVT/Sanity.lean` module)
-- 1. `Basic.lean` (41) + `Defs.lean` (11) = 52 queries
#print axioms LovaszVT.IsVertexTransitive
#print axioms LovaszVT.IsKRegular
#print axioms LovaszVT.IsCubic
#print axioms LovaszVT.IsSimpleCycle
#print axioms LovaszVT.IsSimplePath
#print axioms LovaszVT.HasCycleOfLength
#print axioms LovaszVT.HasPathOfLength
#print axioms LovaszVT.circumference
#print axioms LovaszVT.longestPathOrder
#print axioms LovaszVT.IsHamiltonian
#print axioms LovaszVT.IsTraceable
#print axioms LovaszVT.isKRegular_iff_isRegularOfDegree
#print axioms LovaszVT.degree_map_iso
#print axioms LovaszVT.IsVertexTransitive.degree_eq
#print axioms LovaszVT.IsVertexTransitive.exists_isKRegular
#print axioms LovaszVT.IsSimpleCycle.toSimplePath
#print axioms LovaszVT.IsSimplePath.length_le_card
#print axioms LovaszVT.IsSimpleCycle.length_le_card
#print axioms LovaszVT.IsSimpleCycle.map_iso
#print axioms LovaszVT.IsSimplePath.map_iso
#print axioms LovaszVT.IsSimpleCycle.mono
#print axioms LovaszVT.IsSimplePath.mono
#print axioms LovaszVT.IsSimpleCycle.rotate
#print axioms LovaszVT.IsSimplePath.reverse
#print axioms LovaszVT.IsSimpleCycle.reverse
#print axioms LovaszVT.IsSimplePath.take
#print axioms LovaszVT.IsSimplePath.drop
#print axioms LovaszVT.circumference_le_card
#print axioms LovaszVT.HasCycleOfLength.le_circumference
#print axioms LovaszVT.IsSimpleCycle.length_le_circumference
#print axioms LovaszVT.circumference_le_iff
#print axioms LovaszVT.hasCycleOfLength_circumference
#print axioms LovaszVT.three_le_circumference_of_pos
#print axioms LovaszVT.isHamiltonian_iff_circumference_eq_card
#print axioms LovaszVT.longestPathOrder_le_card
#print axioms LovaszVT.HasPathOfLength.le_longestPathOrder
#print axioms LovaszVT.IsSimplePath.length_le_longestPathOrder
#print axioms LovaszVT.longestPathOrder_le_iff
#print axioms LovaszVT.one_le_longestPathOrder
#print axioms LovaszVT.hasPathOfLength_longestPathOrder
#print axioms LovaszVT.circumference_le_longestPathOrder
#print axioms LovaszVT.isTraceable_iff_longestPathOrder_eq_card
#print axioms LovaszVT.listToWalk
#print axioms LovaszVT.listToWalk_support
#print axioms LovaszVT.IsSimplePath.exists_walk_isPath
#print axioms LovaszVT.IsSimplePath.reachable_induce
#print axioms LovaszVT.Walk.IsPath.toSimplePath
#print axioms LovaszVT.IsSimpleCycle.reachable_compl_of_inter_le_one
#print axioms LovaszVT.exists_simpleCycle_of_min_degree_ge_two
#print axioms LovaszVT.three_le_circumference_of_min_degree_ge_two
#print axioms LovaszVT.IsVertexTransitive.two_le_degree_of_connected
#print axioms LovaszVT.isHamiltonian_of_connected_two_regular

-- 2. `Menger.lean` (11) + `Defs.lean` (2) = 13 queries
#print axioms LovaszVT.IsABPath
#print axioms LovaszVT.IsABSeparator
#print axioms LovaszVT.IsABPath.mono
#print axioms LovaszVT.IsABPath.reverse
#print axioms LovaszVT.exists_isABPath_of_walk
#print axioms LovaszVT.IsABSeparator.hits_walk
#print axioms LovaszVT.IsABPath.exists_minimal_subpath
#print axioms LovaszVT.contractEdge
#print axioms LovaszVT.contractProj
#print axioms LovaszVT.contractProj_adj_or_eq
#print axioms LovaszVT.contractProj_walk_exists
#print axioms LovaszVT.uncontract_abPath
#print axioms LovaszVT.menger_vertex_transversal

-- 3. `LongestCycleLaw.lean` (35) + `Defs.lean` (9) = 44 queries
#print axioms LovaszVT.autSubtypeEquiv
#print axioms LovaszVT.instFintypeAut
#print axioms LovaszVT.transitive_hitting_sum
#print axioms LovaszVT.transitive_hitting_card_mul_ge
#print axioms LovaszVT.exists_aut_inter_card_ge
#print axioms LovaszVT.IsKVertexConnected
#print axioms LovaszVT.extN
#print axioms LovaszVT.mem_extN
#print axioms LovaszVT.extN_image_iso
#print axioms LovaszVT.not_reachable_across_extN
#print axioms LovaszVT.preconnected_induce_compl_image
#print axioms LovaszVT.vt_two_connected
#print axioms LovaszVT.vt_three_connected
#print axioms LovaszVT.isSimpleCycle_append_two
#print axioms LovaszVT.no_path_between_same_endpoint_segments_oriented
#print axioms LovaszVT.no_two_paths_same_segment_oriented
#print axioms LovaszVT.exists_cycle_segment_of_mem_sdiff
#print axioms LovaszVT.segPair
#print axioms LovaszVT.two_longest_cycles_inter_ge_three
#print axioms LovaszVT.sElem
#print axioms LovaszVT.sElem_three
#print axioms LovaszVT.sElem_four
#print axioms LovaszVT.sElem_ge_five
#print axioms LovaszVT.offDiagPairs
#print axioms LovaszVT.card_offDiagPairs
#print axioms LovaszVT.forbidden_diag_product_bound
#print axioms LovaszVT.cycle_segment_endpoints_card_le
#print axioms LovaszVT.same_segment_of_segPair_eq
#print axioms LovaszVT.exists_refined_separator_hit_ge_two
#print axioms LovaszVT.ceilSqrt
#print axioms LovaszVT.ceilDiv
#print axioms LovaszVT.le_ceilSqrt_iff
#print axioms LovaszVT.le_ceilDiv_iff
#print axioms LovaszVT.babaiBound
#print axioms LovaszVT.newCand
#print axioms LovaszVT.devosCand
#print axioms LovaszVT.bNew
#print axioms LovaszVT.bDevos
#print axioms LovaszVT.five_n3_le_three_t5_of_k_bounds
#print axioms LovaszVT.theorem1A_unique_equality_1125
#print axioms LovaszVT.bNew_le_self
#print axioms LovaszVT.bNew_le_newCand
#print axioms LovaszVT.theorem1A_universal_3c5_ge_5n3
#print axioms LovaszVT.theorem1A_babai_crossover_64

-- 4. `CubicTruncation.lean` (31) + `Defs.lean` (3) = 34 queries
#print axioms LovaszVT.CliqueReplacement
#print axioms LovaszVT.TriangleTruncation
#print axioms LovaszVT.instDecidableRelCliqueReplacement
#print axioms LovaszVT.dartFiber
#print axioms LovaszVT.mem_dartFiber
#print axioms LovaszVT.card_dartFiber
#print axioms LovaszVT.card_dart_eq_sum_degree
#print axioms LovaszVT.card_dart_of_isKRegular
#print axioms LovaszVT.isKRegular_cliqueReplacement
#print axioms LovaszVT.cliqueReplacement_eq_symm_of_fst_ne
#print axioms LovaszVT.adj_fst_of_cliqueReplacement_adj
#print axioms LovaszVT.consDartRun
#print axioms LovaszVT.dartRuns
#print axioms LovaszVT.consDartRun_flatten
#print axioms LovaszVT.dartRuns_flatten
#print axioms LovaszVT.dartRuns_ne_nil_of_mem
#print axioms LovaszVT.dartRuns_const_fst
#print axioms LovaszVT.dartRunVerts
#print axioms LovaszVT.dartRunVerts_length
#print axioms LovaszVT.dartRunVerts_getElem
#print axioms LovaszVT.dartRuns_adj_fst_ne
#print axioms LovaszVT.flatten_getElem_of_runs
#print axioms LovaszVT.dartRuns_offset_step
#print axioms LovaszVT.dartRuns_boundary_adj_in_path
#print axioms LovaszVT.dartRuns_interior_length_ge_two
#print axioms LovaszVT.dartRuns_cycle_length_ge_two
#print axioms LovaszVT.cubic_truncation_cycle_lift
#print axioms LovaszVT.cubic_truncation_cycle_proj
#print axioms LovaszVT.cubic_truncation_circumference_eq_three_mul
#print axioms LovaszVT.cubic_truncation_isHamiltonian_iff
#print axioms LovaszVT.cubic_truncation_path_lift
#print axioms LovaszVT.cubic_truncation_path_proj
#print axioms LovaszVT.cubic_truncation_longestPathOrder_eq_three_mul
#print axioms LovaszVT.cubic_truncation_isTraceable_iff

-- 5. `CliqueReplacement.lean` (19) + `Defs.lean` (4) = 23 queries
#print axioms LovaszVT.AllEvenDegree
#print axioms LovaszVT.IsSupereulerian
#print axioms LovaszVT.allEvenDegree_iff
#print axioms LovaszVT.exists_nonnil_closed_trail_at
#print axioms LovaszVT.exists_eulerian_circuit
#print axioms LovaszVT.cliqueReplacement_hamiltonian_iff_supereulerian
#print axioms LovaszVT.cliqueReplacement_even_regular_hamiltonian
#print axioms LovaszVT.edgeBoundary
#print axioms LovaszVT.IsKEdgeCutConnected
#print axioms LovaszVT.mem_edgeBoundary_mk
#print axioms LovaszVT.edgeBoundary_compl
#print axioms LovaszVT.edgeBoundary_singleton
#print axioms LovaszVT.edgeBoundary_image_iso
#print axioms LovaszVT.edgeBoundary_submodular
#print axioms LovaszVT.sum_sdiff_neighbors_eq_edgeBoundary
#print axioms LovaszVT.mader_vt_edge_connectivity
#print axioms LovaszVT.OnFundPath
#print axioms LovaszVT.reachable_deleteEdges_of_not_onFundPath
#print axioms LovaszVT.acyclic_chordless_swap
#print axioms LovaszVT.card_edgeFinset_acyclic_eq
#print axioms LovaszVT.exists_two_edge_disjoint_spanning_trees
#print axioms LovaszVT.jaeger_supereulerian_of_two_spanning_trees
#print axioms LovaszVT.vt_deg_ge_four_cliqueReplacement_hamiltonian

-- 6. `NonCayleyExtremals.lean` (83) + `Defs.lean` (17) = 100 queries
#print axioms LovaszVT.gpAdjBool
#print axioms LovaszVT.gpAdjBool_symm
#print axioms LovaszVT.gpAdjBool_irrefl
#print axioms LovaszVT.GenPetersen
#print axioms LovaszVT.instDecidableRelGenPetersen
#print axioms LovaszVT.gpAdjBool_outer_outer
#print axioms LovaszVT.gpAdjBool_outer_inner
#print axioms LovaszVT.gpAdjBool_inner_outer
#print axioms LovaszVT.gpAdjBool_inner_inner
#print axioms LovaszVT.genPetersen_isCubic
#print axioms LovaszVT.genPetersen_alspach_iso
#print axioms LovaszVT.gp_fgw_alspach_arithmetic_collision
#print axioms LovaszVT.Petersen
#print axioms LovaszVT.petersen_isCubic
#print axioms LovaszVT.petersenAutFn
#print axioms LovaszVT.petersenAutFn_inj
#print axioms LovaszVT.petersenAutFn_adj
#print axioms LovaszVT.petersenAutFn_zero
#print axioms LovaszVT.petersenAut
#print axioms LovaszVT.petersen_isVertexTransitive
#print axioms LovaszVT.petersen_connected
#print axioms LovaszVT.petersen_girth_five
#print axioms LovaszVT.petersen_not_hamiltonian
#print axioms LovaszVT.petersen_circumference_eq_nine
#print axioms LovaszVT.petersen_longestPathOrder_eq_ten
#print axioms LovaszVT.truncPetersen_invariants
#print axioms LovaszVT.s5_involution_fixes_pair
#print axioms LovaszVT.s5_no_regular_subgroup_order_10
#print axioms LovaszVT.s5_no_subgroup_order_30
#print axioms LovaszVT.group336_no_subgroup_order_28_or_84
#print axioms LovaszVT.petersenEdgeList
#print axioms LovaszVT.lpAdjBool
#print axioms LovaszVT.lpAdjBool_symm
#print axioms LovaszVT.lpAdjBool_irrefl
#print axioms LovaszVT.LinePetersen
#print axioms LovaszVT.instDecidableRelLinePetersen
#print axioms LovaszVT.linePetersen_isKRegular_four
#print axioms LovaszVT.lpAutFn
#print axioms LovaszVT.lpAutFn_inj
#print axioms LovaszVT.lpAutFn_adj
#print axioms LovaszVT.lpAutFn_zero
#print axioms LovaszVT.lpAut
#print axioms LovaszVT.linePetersen_isVertexTransitive
#print axioms LovaszVT.lpHamCycle
#print axioms LovaszVT.linePetersen_isHamiltonian
#print axioms LovaszVT.linePetersen_circumference_eq_15
#print axioms LovaszVT.linePetersen_connected
#print axioms LovaszVT.lpHamPathFromZero
#print axioms LovaszVT.linePetersen_hamilton_connected
#print axioms LovaszVT.lpNbrs
#print axioms LovaszVT.lpNbrs_nodup
#print axioms LovaszVT.mem_lpNbrs_iff
#print axioms LovaszVT.Vis15
#print axioms LovaszVT.Vis15.get
#print axioms LovaszVT.Vis15.set
#print axioms LovaszVT.visEmpty
#print axioms LovaszVT.Vis15.get_empty
#print axioms LovaszVT.Vis15.get_set_self
#print axioms LovaszVT.Vis15.get_set_ne
#print axioms LovaszVT.lpDfs
#print axioms LovaszVT.lpDfs_head?
#print axioms LovaszVT.lpDfs_nodup
#print axioms LovaszVT.mem_lpDfs_iff
#print axioms LovaszVT.IsCanonicalLPHamCycle
#print axioms LovaszVT.IsLPHamCyclePair
#print axioms LovaszVT.isLPHamCyclePair_iff_mem_dfs
#print axioms LovaszVT.lpStabFn
#print axioms LovaszVT.lpStabFn_inj
#print axioms LovaszVT.lpStabFn_adj
#print axioms LovaszVT.lpStabFn_zero
#print axioms LovaszVT.lpStab
#print axioms LovaszVT.isLPHamCyclePair_map_stab
#print axioms LovaszVT.lpPaths12
#print axioms LovaszVT.lpPaths13
#print axioms LovaszVT.lpPaths12_length
#print axioms LovaszVT.lpPaths13_length
#print axioms LovaszVT.lpCanonicalHamCycles
#print axioms LovaszVT.lpCycleEdgeFinset
#print axioms LovaszVT.linePetersen_hamCycle_count_eq_160
#print axioms LovaszVT.coxeterAdjBool
#print axioms LovaszVT.coxeterAdjBool_symm
#print axioms LovaszVT.coxeterAdjBool_irrefl
#print axioms LovaszVT.Coxeter
#print axioms LovaszVT.instDecidableRelCoxeter
#print axioms LovaszVT.coxeter_isCubic
#print axioms LovaszVT.coxeterCycle27
#print axioms LovaszVT.coxeterPath28
#print axioms LovaszVT.coxeter_and_truncCoxeter_invariants
#print axioms LovaszVT.g17AdjBool
#print axioms LovaszVT.g17AdjBool_symm
#print axioms LovaszVT.g17AdjBool_irrefl
#print axioms LovaszVT.G17
#print axioms LovaszVT.instDecidableRelG17
#print axioms LovaszVT.g17_heals_under_cliqueReplacement
#print axioms LovaszVT.b14AdjBool
#print axioms LovaszVT.b14AdjBool_symm
#print axioms LovaszVT.b14AdjBool_irrefl
#print axioms LovaszVT.B14
#print axioms LovaszVT.instDecidableRelB14
#print axioms LovaszVT.b14_bridged_not_hamiltonian

-- 7. `Hardening.lean` (95) + `Defs.lean` (7) + `NonCayleyExtremals.lean` (5) + `Basic.lean` (4) + `LongestCycleLaw.lean` (1) = 112 queries
#print axioms LovaszVT.AutGroup
#print axioms LovaszVT.IsArcTransitive
#print axioms LovaszVT.IsCayleyGraph
#print axioms LovaszVT.cycleEdgeFinset
#print axioms LovaszVT.IsCayleyGraph.exists_subgroup_card_eq
#print axioms LovaszVT.path_blocks_le_inter_cut_card_add_one
#print axioms LovaszVT.path_blocks_le_cut_card_add_one
#print axioms LovaszVT.cycle_blocks_le_cut_card
#print axioms LovaszVT.theorem1A_devos_crossover_445
#print axioms LovaszVT.genPetersen_adj_iff
#print axioms LovaszVT.linePetersen_adj_iff
#print axioms LovaszVT.coxeter_adj_iff
#print axioms LovaszVT.g17_adj_iff
#print axioms LovaszVT.b14_adj_iff
#print axioms LovaszVT.cliqueReplacement_same_fiber_iff_common_neighbor
#print axioms LovaszVT.cliqueReplacement_aut_preserves_fst
#print axioms LovaszVT.cliqueReplacement_aut_map_symm
#print axioms LovaszVT.cliqueReplacementLiftDart
#print axioms LovaszVT.cliqueReplacementLiftAut
#print axioms LovaszVT.cliqueReplacementAutEquiv
#print axioms LovaszVT.cliqueReplacementAutEquiv_symm_eq
#print axioms LovaszVT.cliqueReplacement_aut_equiv
#print axioms LovaszVT.cliqueReplacement_isVertexTransitive_iff_isArcTransitive
#print axioms LovaszVT.cliqueReplacement_not_cayley_of_no_subgroup
#print axioms LovaszVT.g17Lobe
#print axioms LovaszVT.g17Cycle12
#print axioms LovaszVT.g17_not_hamiltonian
#print axioms LovaszVT.g17_circumference_eq_12
#print axioms LovaszVT.g17_nonhamiltonian_heals_under_cliqueReplacement
#print axioms LovaszVT.g26AdjBool
#print axioms LovaszVT.g26AdjBool_symm
#print axioms LovaszVT.g26AdjBool_irrefl
#print axioms LovaszVT.G26
#print axioms LovaszVT.instDecidableRelG26
#print axioms LovaszVT.g26_adj_iff
#print axioms LovaszVT.g26MatchBool
#print axioms LovaszVT.H26
#print axioms LovaszVT.instDecidableRelH26
#print axioms LovaszVT.g26Lobe
#print axioms LovaszVT.g26_not_traceable
#print axioms LovaszVT.h26_connected
#print axioms LovaszVT.g26_nontraceable_heals_under_cliqueReplacement
#print axioms LovaszVT.coxShiftFn
#print axioms LovaszVT.coxShiftFn_inj
#print axioms LovaszVT.coxShiftFn_adj
#print axioms LovaszVT.coxShiftIso
#print axioms LovaszVT.coxScaleFn
#print axioms LovaszVT.coxScaleFn_inj
#print axioms LovaszVT.coxScaleFn_adj
#print axioms LovaszVT.coxScaleIso
#print axioms LovaszVT.coxMiss
#print axioms LovaszVT.coxRingVert
#print axioms LovaszVT.coxRingNode
#print axioms LovaszVT.coxRingStart
#print axioms LovaszVT.coxRingEdge
#print axioms LovaszVT.coxRingValid
#print axioms LovaszVT.coxTwoFactorValid
#print axioms LovaszVT.coxTwoFactorAdj
#print axioms LovaszVT.coxCut
#print axioms LovaszVT.coxCut_valid
#print axioms LovaszVT.coxRingNode_nbrs
#print axioms LovaszVT.coxRingNode_mod7
#print axioms LovaszVT.coxRingVert_mod7
#print axioms LovaszVT.coxRingNode_three_distinct
#print axioms LovaszVT.coxHub_nbrs
#print axioms LovaszVT.coxRingNode_bijective
#print axioms LovaszVT.coxeter_not_hamiltonian
#print axioms LovaszVT.coxeter_circumference_eq_27
#print axioms LovaszVT.coxeter_and_truncCoxeter_exact
#print axioms LovaszVT.petersenStar
#print axioms LovaszVT.petersenPair
#print axioms LovaszVT.petersenStar_card
#print axioms LovaszVT.petersenStar_indep
#print axioms LovaszVT.petersenStar_inj
#print axioms LovaszVT.petersenPair_card
#print axioms LovaszVT.petersenPair_inj
#print axioms LovaszVT.petersen_quad_is_star
#print axioms LovaszVT.petersen_indep4_eq_star
#print axioms LovaszVT.petersen_aut_image_star
#print axioms LovaszVT.petersenStarMap
#print axioms LovaszVT.petersenStarMap_spec
#print axioms LovaszVT.petersenStarMap_mul
#print axioms LovaszVT.petersenStarMap_one
#print axioms LovaszVT.petersenAutToS5
#print axioms LovaszVT.petersenAutToS5_star
#print axioms LovaszVT.petersenAutToS5_pair
#print axioms LovaszVT.petersenAutToS5_injective
#print axioms LovaszVT.petersen_not_cayley
#print axioms LovaszVT.truncPetersen_not_cayley
#print axioms LovaszVT.coxTrans28Fn
#print axioms LovaszVT.coxStab12Fn
#print axioms LovaszVT.coxTrans28Fn_inj
#print axioms LovaszVT.coxTrans28Fn_adj
#print axioms LovaszVT.coxTrans28Fn_21
#print axioms LovaszVT.coxStab12Fn_inj
#print axioms LovaszVT.coxStab12Fn_adj
#print axioms LovaszVT.coxStab12Fn_21
#print axioms LovaszVT.coxStab12Fn_triple_inj
#print axioms LovaszVT.coxTrans28Aut
#print axioms LovaszVT.coxStab12Aut
#print axioms LovaszVT.coxeter_isVertexTransitive
#print axioms LovaszVT.coxeter_connected
#print axioms LovaszVT.coxeter_aut_rigidity
#print axioms LovaszVT.coxeter_aut_card_eq_336
#print axioms LovaszVT.coxShiftAut
#print axioms LovaszVT.coxScaleAut
#print axioms LovaszVT.coxeter_sylow7_normalizer_card_eq_42
#print axioms LovaszVT.coxeter_not_cayley
#print axioms LovaszVT.truncCoxeter_not_cayley
#print axioms LovaszVT.sporadics_not_cayley
#print axioms LovaszVT.genPetersen_alspach_iso_exists
#print axioms LovaszVT.linePetersen_undirected_hamCycle_card_eq_160
