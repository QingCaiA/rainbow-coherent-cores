import Rainbow
import Lean
open Lean
set_option pp.funBinderTypes true
#print Rainbow.pairs
#print Rainbow.mass
#print Rainbow.Matches
#print Rainbow.Graph.Copy
#print Rainbow.Graph.Universal
#print Rainbow.Graph.HasCycle
#print Rainbow.Canopy.Layers
#print Rainbow.Canopy.RainbowOn
#print Rainbow.Link84.Reject
#print Rainbow.Link84.Feedback
#print Rainbow.Crown.Test
#print Rainbow.Ports.Pass
#print Rainbow.Cone.Pattern
#print Rainbow.Hinge.Order
#print Rainbow.Long.Border
#print Rainbow.scale
#print Rainbow.cubeScale
#print Rainbow.ChainRate.rate
#print Rainbow.Canopy.rate
#print Rainbow.Nested.sixth
#print Rainbow.Long.eighth
#print Rainbow.Core88.prim
#print Rainbow.Core88.alt
#print Rainbow.Core88.menu
#print Rainbow.Core88.front
#print Rainbow.Core88.Fits
#print Rainbow.Core88.Move
#print Rainbow.Core88.Clear
#print Rainbow.Core88.Locked
#print Rainbow.Core88.core
#print Rainbow.Core88.Trace
#print Rainbow.Core88.Sends
#print Rainbow.Core88.Jam
#print Rainbow.Core88.Ladder.sites
#print Rainbow.Core88.Ladder.edge
#print Rainbow.Core88.Enforce
#print Rainbow.Core88.Hub
#print Rainbow.Core88.Toll
#print Rainbow.Core88.Branch
#print Rainbow.Core88.Deep
#print Rainbow.Core88.UniqueToll
#print Rainbow.Core88.UniqueDeep
#print Rainbow.Core88.Cap
#print Rainbow.Core88.Floor
#print Rainbow.Core88.DenseOK
#print Rainbow.Core88.Accept
#print Rainbow.Core88.price
#print Rainbow.Core88.score
#print Rainbow.Core88.value
#print Rainbow.Core88.test
#print Rainbow.Core88.grade
#check Rainbow.Gem.allocate
#print axioms Rainbow.Gem.allocate
#check Rainbow.any_budget
#print axioms Rainbow.any_budget
#check Rainbow.Core88.hub_triangle
#print axioms Rainbow.Core88.hub_triangle
#check Rainbow.Core88.seven_saturated
#print axioms Rainbow.Core88.seven_saturated
#check Rainbow.Core88.seven_frontier
#print axioms Rainbow.Core88.seven_frontier
#check Rainbow.Core88.Ladder.cycle
#print axioms Rainbow.Core88.Ladder.cycle
#check Rainbow.Core88.Ladder.graded
#print axioms Rainbow.Core88.Ladder.graded
#check Rainbow.Hinge.incidence
#print axioms Rainbow.Hinge.incidence
#check Rainbow.Hinge.incident
#print axioms Rainbow.Hinge.incident
#check Rainbow.Hinge.join_arms
#print axioms Rainbow.Hinge.join_arms
#check Rainbow.Hinge.deep_frame
#print axioms Rainbow.Hinge.deep_frame
#check Rainbow.Gem.exact_bill
#print axioms Rainbow.Gem.exact_bill
#check Rainbow.Gem.thin_split
#print axioms Rainbow.Gem.thin_split
#check Rainbow.Gem.sizes
#print axioms Rainbow.Gem.sizes
#check Rainbow.Gem.base_case
#print axioms Rainbow.Gem.base_case
#check Rainbow.Gem.Revised.exact_bill
#print axioms Rainbow.Gem.Revised.exact_bill
#check Rainbow.Gem.Revised.thin_split
#print axioms Rainbow.Gem.Revised.thin_split
#check Rainbow.Gem.Revised.sizes
#print axioms Rainbow.Gem.Revised.sizes
#check Rainbow.Gem.Revised.base_case
#print axioms Rainbow.Gem.Revised.base_case
#check Rainbow.Hinge.transfer
#print axioms Rainbow.Hinge.transfer
#check Rainbow.Hinge.exact_completion
#print axioms Rainbow.Hinge.exact_completion
#check Rainbow.Hinge.maximum_edges
#print axioms Rainbow.Hinge.maximum_edges
#check Rainbow.Hinge.subcone_lower
#print axioms Rainbow.Hinge.subcone_lower
#check Rainbow.Hinge.block_order
#print axioms Rainbow.Hinge.block_order
#check Rainbow.Book.simple
#print axioms Rainbow.Book.simple
#check Rainbow.Book.diamond_graph
#print axioms Rainbow.Book.diamond_graph
#check Rainbow.Book.from_pack
#print axioms Rainbow.Book.from_pack
#check Rainbow.Book.to_page
#print axioms Rainbow.Book.to_page
#check Rainbow.Book.page_ring
#print axioms Rainbow.Book.page_ring
#check Rainbow.Book.book_bound
#print axioms Rainbow.Book.book_bound
#check Rainbow.Book.book_witness
#print axioms Rainbow.Book.book_witness
#check Rainbow.Book.grow
#print axioms Rainbow.Book.grow
#check Rainbow.Book.every_order
#print axioms Rainbow.Book.every_order
#check Rainbow.Book.parameters
#print axioms Rainbow.Book.parameters
#check Rainbow.Book.all_books
#print axioms Rainbow.Book.all_books
#check Rainbow.Book.books
#print axioms Rainbow.Book.books
#check Rainbow.Long.Legal.flip
#print axioms Rainbow.Long.Legal.flip
#check Rainbow.Long.stepEdge
#print axioms Rainbow.Long.stepEdge
#check Rainbow.scale_large
#print axioms Rainbow.scale_large
#check Rainbow.budget_of_divisors
#print axioms Rainbow.budget_of_divisors
#check Rainbow.eventual_budget
#print axioms Rainbow.eventual_budget
#check Rainbow.square_budget
#print axioms Rainbow.square_budget
#check Rainbow.strong_budget
#print axioms Rainbow.strong_budget
#check Rainbow.Ports.sparse
#print axioms Rainbow.Ports.sparse
#check Rainbow.Ports.Full.pos
#print axioms Rainbow.Ports.Full.pos
#check Rainbow.Ports.Full.tight
#print axioms Rainbow.Ports.Full.tight
#check Rainbow.Ports.Inside.mono
#print axioms Rainbow.Ports.Inside.mono
#check Rainbow.Ports.bridge
#print axioms Rainbow.Ports.bridge
#check Rainbow.Crown.necessary_realization
#print axioms Rainbow.Crown.necessary_realization
#check Rainbow.Crown.reject
#print axioms Rainbow.Crown.reject
#check Rainbow.Crown.small
#print axioms Rainbow.Crown.small
#check Rainbow.Crown.exclusive
#print axioms Rainbow.Crown.exclusive
#check Rainbow.Crown.necessary
#print axioms Rainbow.Crown.necessary
#check Rainbow.Book.mass_eq
#print axioms Rainbow.Book.mass_eq
#check Rainbow.Book.twice_forward
#print axioms Rainbow.Book.twice_forward
#check Rainbow.Book.internal
#print axioms Rainbow.Book.internal
#check Rainbow.Book.total_price
#print axioms Rainbow.Book.total_price
#check Rainbow.Book.price_cap
#print axioms Rainbow.Book.price_cap
#check Rainbow.Book.star_price
#print axioms Rainbow.Book.star_price
#check Rainbow.Canopy.simultaneous_lower
#print axioms Rainbow.Canopy.simultaneous_lower
#check Rainbow.Canopy.above_linear
#print axioms Rainbow.Canopy.above_linear
#check Rainbow.Canopy.linear_iff
#print axioms Rainbow.Canopy.linear_iff
#check Rainbow.Canopy.interval
#print axioms Rainbow.Canopy.interval
#check Rainbow.Canopy.bottleneck
#print axioms Rainbow.Canopy.bottleneck
#check Rainbow.Canopy.residual
#print axioms Rainbow.Canopy.residual
#check Rainbow.Canopy.classification
#print axioms Rainbow.Canopy.classification
#check Rainbow.Hinge.flexible_cover
#print axioms Rainbow.Hinge.flexible_cover
#check Rainbow.Hinge.collapse
#print axioms Rainbow.Hinge.collapse
#check Rainbow.Hinge.force_frame
#print axioms Rainbow.Hinge.force_frame
#check Rainbow.Hinge.congr_grown
#print axioms Rainbow.Hinge.congr_grown
#check Rainbow.Hinge.completion
#print axioms Rainbow.Hinge.completion
#check Rainbow.Canopy.mass_limit
#print axioms Rainbow.Canopy.mass_limit
#check Rainbow.Link84.incompatible
#print axioms Rainbow.Link84.incompatible
#check Rainbow.Link84.converse
#print axioms Rainbow.Link84.converse
#check Rainbow.mem_pairs
#print axioms Rainbow.mem_pairs
#check Rainbow.mem_nbr
#print axioms Rainbow.mem_nbr
#check Rainbow.mass_mono
#print axioms Rainbow.mass_mono
#check Rainbow.Caps.sub
#print axioms Rainbow.Caps.sub
#check Rainbow.mass_sum
#print axioms Rainbow.mass_sum
#check Rainbow.mass_le
#print axioms Rainbow.mass_le
#check Rainbow.mass_bound
#print axioms Rainbow.mass_bound
#check Rainbow.mass_rows
#print axioms Rainbow.mass_rows
#check Rainbow.across
#print axioms Rainbow.across
#check Rainbow.degree_bound
#print axioms Rainbow.degree_bound
#check Rainbow.mass_drop
#print axioms Rainbow.mass_drop
#check Rainbow.remove_loss
#print axioms Rainbow.remove_loss
#check Rainbow.Gluing.restrict_copy
#print axioms Rainbow.Gluing.restrict_copy
#check Rainbow.Gluing.simultaneous
#print axioms Rainbow.Gluing.simultaneous
#check Rainbow.Gluing.criterion
#print axioms Rainbow.Gluing.criterion
#check Rainbow.Gluing.full
#print axioms Rainbow.Gluing.full
#check Rainbow.Hinge.separate
#print axioms Rainbow.Hinge.separate
#check Rainbow.Hinge.decide_apex
#print axioms Rainbow.Hinge.decide_apex
#check Rainbow.Hinge.two_trees
#print axioms Rainbow.Hinge.two_trees
#check Rainbow.Hinge.classification
#print axioms Rainbow.Hinge.classification
#check Rainbow.charge
#print axioms Rainbow.charge
#check Rainbow.square_delete
#print axioms Rainbow.square_delete
#check Rainbow.forbidden_clean
#print axioms Rainbow.forbidden_clean
#check Rainbow.find_red
#print axioms Rainbow.find_red
#check Rainbow.cycle_delete
#print axioms Rainbow.cycle_delete
#check Rainbow.Canopy.descend
#print axioms Rainbow.Canopy.descend
#check Rainbow.Canopy.obstruction
#print axioms Rainbow.Canopy.obstruction
#check Rainbow.Canopy.two_views
#print axioms Rainbow.Canopy.two_views
#check Rainbow.Canopy.one_view
#print axioms Rainbow.Canopy.one_view
#check Rainbow.Book.book_upper
#print axioms Rainbow.Book.book_upper
#check Rainbow.Book.quotas
#print axioms Rainbow.Book.quotas
#check Rainbow.Book.diamond_witness
#print axioms Rainbow.Book.diamond_witness
#check Rainbow.Book.diamond
#print axioms Rainbow.Book.diamond
#check Rainbow.Book.local_bound
#print axioms Rainbow.Book.local_bound
#check Rainbow.Book.diamond_bound
#print axioms Rainbow.Book.diamond_bound
#check Rainbow.Book.union_cost
#print axioms Rainbow.Book.union_cost
#check Rainbow.Book.Grid.cost
#print axioms Rainbow.Book.Grid.cost
#check Rainbow.Book.Grid.disjoint_sides
#print axioms Rainbow.Book.Grid.disjoint_sides
#check Rainbow.Book.Grid.free_tip
#print axioms Rainbow.Book.Grid.free_tip
#check Rainbow.Book.Grid.compare_edges
#print axioms Rainbow.Book.Grid.compare_edges
#check Rainbow.Book.Grid.impossible
#print axioms Rainbow.Book.Grid.impossible
#check Rainbow.Book.delete_step
#print axioms Rainbow.Book.delete_step
#check Rainbow.Link84.mono
#print axioms Rainbow.Link84.mono
#check Rainbow.Link84.linear_transfer
#print axioms Rainbow.Link84.linear_transfer
#check Rainbow.Link84.not_preserved
#print axioms Rainbow.Link84.not_preserved
#check Rainbow.Link84.carry
#print axioms Rainbow.Link84.carry
#check Rainbow.Link84.stable_rate
#print axioms Rainbow.Link84.stable_rate
#check Rainbow.Link84.unstable_middle
#print axioms Rainbow.Link84.unstable_middle
#check Rainbow.Link84.dichotomy
#print axioms Rainbow.Link84.dichotomy
#check Rainbow.Core88.deep
#print axioms Rainbow.Core88.deep
#check Rainbow.Core88.deep_bound
#print axioms Rainbow.Core88.deep_bound
#check Rainbow.Link84.View.before
#print axioms Rainbow.Link84.View.before
#check Rainbow.Link84.View.cross
#print axioms Rainbow.Link84.View.cross
#check Rainbow.Link84.View.used
#print axioms Rainbow.Link84.View.used
#check Rainbow.Link84.View.charge
#print axioms Rainbow.Link84.View.charge
#check Rainbow.Link84.View.outer_mark
#print axioms Rainbow.Link84.View.outer_mark
#check Rainbow.Link84.View.long_charge
#print axioms Rainbow.Link84.View.long_charge
#check Rainbow.Link84.View.budget
#print axioms Rainbow.Link84.View.budget
#check Rainbow.layer_nested
#print axioms Rainbow.layer_nested
#check Rainbow.layer_sub
#print axioms Rainbow.layer_sub
#check Rainbow.layer_next
#print axioms Rainbow.layer_next
#check Rainbow.place_forest
#print axioms Rainbow.place_forest
#check Rainbow.layer_mass
#print axioms Rainbow.layer_mass
#check Rainbow.layer_supply
#print axioms Rainbow.layer_supply
#check Rainbow.embed_pseudoforest
#print axioms Rainbow.embed_pseudoforest
#check Rainbow.ring_next
#print axioms Rainbow.ring_next
#check Rainbow.Rings.info
#print axioms Rainbow.Rings.info
#check Rainbow.ForestOver.info
#print axioms Rainbow.ForestOver.info
#check Rainbow.ForestOver.mono
#print axioms Rainbow.ForestOver.mono
#check Rainbow.one_ring
#print axioms Rainbow.one_ring
#check Rainbow.Graph.degree_two
#print axioms Rainbow.Graph.degree_two
#check Rainbow.Graph.find_cycle
#print axioms Rainbow.Graph.find_cycle
#check Rainbow.Graph.Circuit.sub
#print axioms Rainbow.Graph.Circuit.sub
#check Rainbow.Graph.Circuit.arc
#print axioms Rainbow.Graph.Circuit.arc
#check Rainbow.Graph.Circuit.two
#print axioms Rainbow.Graph.Circuit.two
#check Rainbow.Graph.Circuit.neighbors
#print axioms Rainbow.Graph.Circuit.neighbors
#check Rainbow.Graph.Circuit.exhaust
#print axioms Rainbow.Graph.Circuit.exhaust
#check Rainbow.Graph.Circuit.avoid
#print axioms Rainbow.Graph.Circuit.avoid
#check Rainbow.Graph.orient_regular
#print axioms Rainbow.Graph.orient_regular
#check Rainbow.Graph.orient
#print axioms Rainbow.Graph.orient
#check Rainbow.Graph.oriented
#print axioms Rainbow.Graph.oriented
#check Rainbow.cyclic_copy_ring
#print axioms Rainbow.cyclic_copy_ring
#check Rainbow.RingSupply.spare
#print axioms Rainbow.RingSupply.spare
#check Rainbow.tint_eq
#print axioms Rainbow.tint_eq
#check Rainbow.place_rings
#print axioms Rainbow.place_rings
#check Rainbow.Core88.Ladder.tri
#print axioms Rainbow.Core88.Ladder.tri
#check Rainbow.Core88.Ladder.root
#print axioms Rainbow.Core88.Ladder.root
#check Rainbow.Core88.Ladder.visible
#print axioms Rainbow.Core88.Ladder.visible
#check Rainbow.Core88.Ladder.hidden
#print axioms Rainbow.Core88.Ladder.hidden
#check Rainbow.Core88.Ladder.digit_node
#print axioms Rainbow.Core88.Ladder.digit_node
#check Rainbow.Core88.Ladder.center
#print axioms Rainbow.Core88.Ladder.center
#check Rainbow.Core88.Ladder.position
#print axioms Rainbow.Core88.Ladder.position
#check Rainbow.Core88.Ladder.terminal_leaf
#print axioms Rainbow.Core88.Ladder.terminal_leaf
#check Rainbow.Core88.Ladder.heavy_index
#print axioms Rainbow.Core88.Ladder.heavy_index
#check Rainbow.Core88.Ladder.old_match
#print axioms Rainbow.Core88.Ladder.old_match
#check Rainbow.Core88.Ladder.no_conflict
#print axioms Rainbow.Core88.Ladder.no_conflict
#check Rainbow.Core88.Ladder.no_test
#print axioms Rainbow.Core88.Ladder.no_test
#check Rainbow.Book.exact_host
#print axioms Rainbow.Book.exact_host
#check Rainbow.Book.rename
#print axioms Rainbow.Book.rename
#check Rainbow.Book.base_host
#print axioms Rainbow.Book.base_host
#check Rainbow.Link84.stars_witness
#print axioms Rainbow.Link84.stars_witness
#check Rainbow.Link84.paths_witness
#print axioms Rainbow.Link84.paths_witness
#check Rainbow.Link84.stars_local
#print axioms Rainbow.Link84.stars_local
#check Rainbow.Link84.paths_local
#print axioms Rainbow.Link84.paths_local
#check Rainbow.Gem.any_larger
#print axioms Rainbow.Gem.any_larger
#check Rainbow.Gem.Revised.any_larger
#print axioms Rainbow.Gem.Revised.any_larger
#check Rainbow.Canopy.degeneracy
#print axioms Rainbow.Canopy.degeneracy
#check Rainbow.Canopy.simple
#print axioms Rainbow.Canopy.simple
#check Rainbow.Canopy.grow
#print axioms Rainbow.Canopy.grow
#check Rainbow.Canopy.long_path
#print axioms Rainbow.Canopy.long_path
#check Rainbow.Canopy.two_forks
#print axioms Rainbow.Canopy.two_forks
#check Rainbow.Canopy.double_star
#print axioms Rainbow.Canopy.double_star
#check Rainbow.Canopy.fourth_order
#print axioms Rainbow.Canopy.fourth_order
#check Rainbow.Link84.cut_sym
#print axioms Rainbow.Link84.cut_sym
#check Rainbow.Link84.test_edge
#print axioms Rainbow.Link84.test_edge
#check Rainbow.Link84.connected
#print axioms Rainbow.Link84.connected
#check Rainbow.Link84.exact_two
#print axioms Rainbow.Link84.exact_two
#check Rainbow.Link84.deficit
#print axioms Rainbow.Link84.deficit
#check Rainbow.Link84.failure
#print axioms Rainbow.Link84.failure
#check Rainbow.Link84.three_books
#print axioms Rainbow.Link84.three_books
#check Rainbow.Link84.two_fans
#print axioms Rainbow.Link84.two_fans
#check Rainbow.cubeScale_pow
#print axioms Rainbow.cubeScale_pow
#check Rainbow.book_budget
#print axioms Rainbow.book_budget
#check Rainbow.square_bound
#print axioms Rainbow.square_bound
#check Rainbow.square
#print axioms Rainbow.square
#check Rainbow.cycle_bound
#print axioms Rainbow.cycle_bound
#check Rainbow.bound_mono
#print axioms Rainbow.bound_mono
#check Rainbow.protected_ring
#print axioms Rainbow.protected_ring
#check Rainbow.force
#print axioms Rainbow.force
#check Rainbow.Cone.pattern_of_copy
#print axioms Rainbow.Cone.pattern_of_copy
#check Rainbow.Cone.simultaneous
#print axioms Rainbow.Cone.simultaneous
#check Rainbow.Cone.exclude
#print axioms Rainbow.Cone.exclude
#check Rainbow.Cone.threshold
#print axioms Rainbow.Cone.threshold
#check Rainbow.Cone.noncone
#print axioms Rainbow.Cone.noncone
#check Rainbow.Link84.feedback_of_cover
#print axioms Rainbow.Link84.feedback_of_cover
#check Rainbow.Link84.cover_of_feedback
#print axioms Rainbow.Link84.cover_of_feedback
#check Rainbow.Link84.all_extensions
#print axioms Rainbow.Link84.all_extensions
#check Rainbow.Link84.universal_law
#print axioms Rainbow.Link84.universal_law
#check Rainbow.Book.Frame.pos
#print axioms Rainbow.Book.Frame.pos
#check Rainbow.Book.Frame.sp
#print axioms Rainbow.Book.Frame.sp
#check Rainbow.Book.Frame.shortD
#print axioms Rainbow.Book.Frame.shortD
#check Rainbow.Book.Frame.shortJ
#print axioms Rainbow.Book.Frame.shortJ
#check Rainbow.Book.Frame.large_cap
#print axioms Rainbow.Book.Frame.large_cap
#check Rainbow.Book.Frame.nr
#print axioms Rainbow.Book.Frame.nr
#check Rainbow.Book.Frame.exceptions
#print axioms Rainbow.Book.Frame.exceptions
#check Rainbow.Book.Frame.dim
#print axioms Rainbow.Book.Frame.dim
#check Rainbow.Book.Frame.total
#print axioms Rainbow.Book.Frame.total
#check Rainbow.Book.Frame.enough
#print axioms Rainbow.Book.Frame.enough
#check Rainbow.Core88.linear_floor
#print axioms Rainbow.Core88.linear_floor
#check Rainbow.Core88.middle_floor
#print axioms Rainbow.Core88.middle_floor
#check Rainbow.Core88.p_floor
#print axioms Rainbow.Core88.p_floor
#check Rainbow.Core88.highest
#print axioms Rainbow.Core88.highest
#check Rainbow.Core88.frontier
#print axioms Rainbow.Core88.frontier
#check Rainbow.Core88.selected
#print axioms Rainbow.Core88.selected
#check Rainbow.Core88.saturated
#print axioms Rainbow.Core88.saturated
#check Rainbow.Gem.few_light
#print axioms Rainbow.Gem.few_light
#check Rainbow.Gem.small_row
#print axioms Rainbow.Gem.small_row
#check Rainbow.Gem.bright_size
#print axioms Rainbow.Gem.bright_size
#check Rainbow.Gem.layers
#print axioms Rainbow.Gem.layers
#check Rainbow.Gem.list_bound
#print axioms Rainbow.Gem.list_bound
#check Rainbow.Core88.prepend
#print axioms Rainbow.Core88.prepend
#check Rainbow.Core88.trace_iff
#print axioms Rainbow.Core88.trace_iff
#check Rainbow.Core88.step_iff
#print axioms Rainbow.Core88.step_iff
#check Rainbow.Link84.wedge
#print axioms Rainbow.Link84.wedge
#check Rainbow.Link84.graft_sym
#print axioms Rainbow.Link84.graft_sym
#check Rainbow.Link84.graft_loop
#print axioms Rainbow.Link84.graft_loop
#check Rainbow.Link84.site_card
#print axioms Rainbow.Link84.site_card
#check Rainbow.Link84.grow_seven
#print axioms Rainbow.Link84.grow_seven
#check Rainbow.Graph.copy_iff
#print axioms Rainbow.Graph.copy_iff
#check Rainbow.Graph.universal_iff
#print axioms Rainbow.Graph.universal_iff
#check Rainbow.Graph.threshold
#print axioms Rainbow.Graph.threshold
#check Rainbow.Graph.edge_insert
#print axioms Rainbow.Graph.edge_insert
#check Rainbow.Graph.connected_sparse
#print axioms Rainbow.Graph.connected_sparse
#check Rainbow.Graph.dense_cycle
#print axioms Rainbow.Graph.dense_cycle
#check Rainbow.Graph.unicyclic_threshold
#print axioms Rainbow.Graph.unicyclic_threshold
#check Rainbow.Book.select_grid
#print axioms Rainbow.Book.select_grid
#check Rainbow.Book.Grid.left
#print axioms Rainbow.Book.Grid.left
#check Rainbow.Book.Grid.tip
#print axioms Rainbow.Book.Grid.tip
#check Rainbow.Book.Grid.right
#print axioms Rainbow.Book.Grid.right
#check Rainbow.Book.Grid.apart
#print axioms Rainbow.Book.Grid.apart
#check Rainbow.Book.Grid.color
#print axioms Rainbow.Book.Grid.color
#check Rainbow.Book.Grid.red
#print axioms Rainbow.Book.Grid.red
#check Rainbow.Book.Grid.light
#print axioms Rainbow.Book.Grid.light
#check Rainbow.Book.Grid.columns
#print axioms Rainbow.Book.Grid.columns
#check Rainbow.Book.Grid.lift_left
#print axioms Rainbow.Book.Grid.lift_left
#check Rainbow.Book.Grid.lift_right
#print axioms Rainbow.Book.Grid.lift_right
#check Rainbow.Book.Grid.repeat_color
#print axioms Rainbow.Book.Grid.repeat_color
#check Rainbow.Book.Grid.units
#print axioms Rainbow.Book.Grid.units
#check Rainbow.Book.Grid.deviation
#print axioms Rainbow.Book.Grid.deviation
#check Rainbow.Book.Grid.red_again
#print axioms Rainbow.Book.Grid.red_again
#check Rainbow.Book.Grid.spine_red
#print axioms Rainbow.Book.Grid.spine_red
#check Rainbow.Book.Grid.thin_cost
#print axioms Rainbow.Book.Grid.thin_cost
#check Rainbow.Book.Grid.expensive
#print axioms Rainbow.Book.Grid.expensive
#check Rainbow.Book.Grid.thick_cost
#print axioms Rainbow.Book.Grid.thick_cost
#check Rainbow.Long.ground
#print axioms Rainbow.Long.ground
#check Rainbow.Gem.inside_cap
#print axioms Rainbow.Gem.inside_cap
#check Rainbow.Gem.outside_cap
#print axioms Rainbow.Gem.outside_cap
#check Rainbow.Gem.right_sym
#print axioms Rainbow.Gem.right_sym
#check Rainbow.Gem.sum_outside
#print axioms Rainbow.Gem.sum_outside
#check Rainbow.Gem.sum_inside
#print axioms Rainbow.Gem.sum_inside
#check Rainbow.Gem.right_mass
#print axioms Rainbow.Gem.right_mass
#check Rainbow.Gem.group_total
#print axioms Rainbow.Gem.group_total
#check HallMarriageTheorem.hall_cond_of_erase
#print axioms HallMarriageTheorem.hall_cond_of_erase
#check HallMarriageTheorem.hall_hard_inductive_step_A
#print axioms HallMarriageTheorem.hall_hard_inductive_step_A
#check HallMarriageTheorem.hall_cond_of_restrict
#print axioms HallMarriageTheorem.hall_cond_of_restrict
#check HallMarriageTheorem.hall_cond_of_compl
#print axioms HallMarriageTheorem.hall_cond_of_compl
#check HallMarriageTheorem.hall_hard_inductive_step_B
#print axioms HallMarriageTheorem.hall_hard_inductive_step_B
#check HallMarriageTheorem.hall_hard_inductive
#print axioms HallMarriageTheorem.hall_hard_inductive
#check Finset.all_card_le_biUnion_card_iff_existsInjective'
#print axioms Finset.all_card_le_biUnion_card_iff_existsInjective'
#check Rainbow.harmonic
#print axioms Rainbow.harmonic
#check Rainbow.Core88.finite_test
#print axioms Rainbow.Core88.finite_test
#check Rainbow.Core88.score_le
#print axioms Rainbow.Core88.score_le
#check Rainbow.Core88.passes
#print axioms Rainbow.Core88.passes
#check Rainbow.Core88.fails
#print axioms Rainbow.Core88.fails
#check Rainbow.Core88.dense_cap
#print axioms Rainbow.Core88.dense_cap
#check Rainbow.Core88.cycle_cap
#print axioms Rainbow.Core88.cycle_cap
#check Rainbow.Core88.ceiling
#print axioms Rainbow.Core88.ceiling
#check Rainbow.Core88.envelope
#print axioms Rainbow.Core88.envelope
#check Rainbow.Core88.compare
#print axioms Rainbow.Core88.compare
#check Rainbow.Core88.order_floor
#print axioms Rainbow.Core88.order_floor
#check Rainbow.Core88.necessary
#print axioms Rainbow.Core88.necessary
#check Rainbow.Core88.close
#print axioms Rainbow.Core88.close
#check Rainbow.Link84.old_four
#print axioms Rainbow.Link84.old_four
#check Rainbow.Link84.inherit_low
#print axioms Rainbow.Link84.inherit_low
#check Rainbow.Link84.inherit_test
#print axioms Rainbow.Link84.inherit_test
#check Rainbow.Gem.Revised.host_size
#print axioms Rainbow.Gem.Revised.host_size
#check Rainbow.Gem.Revised.universal_marked
#print axioms Rainbow.Gem.Revised.universal_marked
#check Rainbow.Core88.Ladder.sym
#print axioms Rainbow.Core88.Ladder.sym
#check Rainbow.Core88.Ladder.loop
#print axioms Rainbow.Core88.Ladder.loop
#check Rainbow.Core88.Ladder.apex
#print axioms Rainbow.Core88.Ladder.apex
#check Rainbow.Core88.Ladder.mem
#print axioms Rainbow.Core88.Ladder.mem
#check Rainbow.Core88.Ladder.out
#print axioms Rainbow.Core88.Ladder.out
#check Rainbow.Core88.Ladder.side_edge
#print axioms Rainbow.Core88.Ladder.side_edge
#check Rainbow.Core88.Ladder.path_edge
#print axioms Rainbow.Core88.Ladder.path_edge
#check Rainbow.Core88.Ladder.arm
#print axioms Rainbow.Core88.Ladder.arm
#check Rainbow.Core88.Ladder.heavy
#print axioms Rainbow.Core88.Ladder.heavy
#check Rainbow.Core88.Ladder.leaf
#print axioms Rainbow.Core88.Ladder.leaf
#check Rainbow.Core88.Ladder.chain
#print axioms Rainbow.Core88.Ladder.chain
#check Rainbow.Core88.Ladder.blocked
#print axioms Rainbow.Core88.Ladder.blocked
#check Rainbow.Core88.Ladder.forest
#print axioms Rainbow.Core88.Ladder.forest
#check Rainbow.Link84.seven
#print axioms Rainbow.Link84.seven
#check Rainbow.Link84.View.free
#print axioms Rainbow.Link84.View.free
#check Rainbow.Link84.View.same
#print axioms Rainbow.Link84.View.same
#check Rainbow.Link84.View.later
#print axioms Rainbow.Link84.View.later
#check Rainbow.Link84.View.late_palette
#print axioms Rainbow.Link84.View.late_palette
#check Rainbow.Link84.View.one_late
#print axioms Rainbow.Link84.View.one_late
#check Rainbow.Canopy.map_layers
#print axioms Rainbow.Canopy.map_layers
#check Rainbow.Canopy.grow_layers
#print axioms Rainbow.Canopy.grow_layers
#check Rainbow.Canopy.any_larger
#print axioms Rainbow.Canopy.any_larger
#check Rainbow.Canopy.construct
#print axioms Rainbow.Canopy.construct
#check Rainbow.Gem.symmetric
#print axioms Rainbow.Gem.symmetric
#check Rainbow.Gem.mixed_cost
#print axioms Rainbow.Gem.mixed_cost
#check Rainbow.Gem.bill_add
#print axioms Rainbow.Gem.bill_add
#check Rainbow.Gem.split_mass
#print axioms Rainbow.Gem.split_mass
#check Rainbow.Gem.bill_sum
#print axioms Rainbow.Gem.bill_sum
#check Rainbow.Gem.ledger
#print axioms Rainbow.Gem.ledger
#check Rainbow.Long.design6
#print axioms Rainbow.Long.design6
#check Rainbow.Graph.copy_of_degrees
#print axioms Rainbow.Graph.copy_of_degrees
#check Rainbow.Graph.linear_lower
#print axioms Rainbow.Graph.linear_lower
#check Rainbow.Link84.off_apex
#print axioms Rainbow.Link84.off_apex
#check Rainbow.Link84.local_structure_three
#print axioms Rainbow.Link84.local_structure_three
#check Rainbow.Link84.local_structure
#print axioms Rainbow.Link84.local_structure
#check Rainbow.Link84.local_middle
#print axioms Rainbow.Link84.local_middle
#check Rainbow.Nested.flip
#print axioms Rainbow.Nested.flip
#check Rainbow.Nested.esym
#print axioms Rainbow.Nested.esym
#check Rainbow.Nested.keep
#print axioms Rainbow.Nested.keep
#check Rainbow.Nested.stepMark
#print axioms Rainbow.Nested.stepMark
#check Rainbow.Nested.mass_step
#print axioms Rainbow.Nested.mass_step
#check Rainbow.Gem.count_filter_map
#print axioms Rainbow.Gem.count_filter_map
#check Rainbow.Gem.marked_map
#print axioms Rainbow.Gem.marked_map
#check Rainbow.Gem.marked_grow
#print axioms Rainbow.Gem.marked_grow
#check Rainbow.Gem.marked_paint
#print axioms Rainbow.Gem.marked_paint
#check Rainbow.ModuleColor.parts
#print axioms Rainbow.ModuleColor.parts
#check Rainbow.twins_realize
#print axioms Rainbow.twins_realize
#check Rainbow.module_realize
#print axioms Rainbow.module_realize
#check Rainbow.Canopy.slot_size
#print axioms Rainbow.Canopy.slot_size
#check Rainbow.Canopy.whole
#print axioms Rainbow.Canopy.whole
#check Rainbow.Canopy.split_fixed
#print axioms Rainbow.Canopy.split_fixed
#check Rainbow.Canopy.extra_le
#print axioms Rainbow.Canopy.extra_le
#check Rainbow.Canopy.layout
#print axioms Rainbow.Canopy.layout
#check Rainbow.Canopy.mosaic_sym
#print axioms Rainbow.Canopy.mosaic_sym
#check Rainbow.Canopy.account
#print axioms Rainbow.Canopy.account
#check Rainbow.Book.layers
#print axioms Rainbow.Book.layers
#check Rainbow.Nested.allocate
#print axioms Rainbow.Nested.allocate
#check Rainbow.Cone.tree_count
#print axioms Rainbow.Cone.tree_count
#check Rainbow.Cone.tree_linear
#print axioms Rainbow.Cone.tree_linear
#check Rainbow.Nested.design
#print axioms Rainbow.Nested.design
#check Rainbow.Core88.menu_swap
#print axioms Rainbow.Core88.menu_swap
#check Rainbow.Core88.available
#print axioms Rainbow.Core88.available
#check Rainbow.Core88.hall
#print axioms Rainbow.Core88.hall
#check Rainbow.Core88.move_restrict
#print axioms Rainbow.Core88.move_restrict
#check Rainbow.Core88.untouched
#print axioms Rainbow.Core88.untouched
#check Rainbow.Core88.invariance
#print axioms Rainbow.Core88.invariance
#check Rainbow.Core88.greatest
#print axioms Rainbow.Core88.greatest
#check Rainbow.Core88.terminal
#print axioms Rainbow.Core88.terminal
#check Rainbow.Core88.empty_iff
#print axioms Rainbow.Core88.empty_iff
#check Rainbow.Gem.short_lists
#print axioms Rainbow.Gem.short_lists
#check Rainbow.Gem.unlisted
#print axioms Rainbow.Gem.unlisted
#check Rainbow.Graph.OrderedSplit.split
#print axioms Rainbow.Graph.OrderedSplit.split
#check Rainbow.Graph.ordered_of_copy
#print axioms Rainbow.Graph.ordered_of_copy
#check Rainbow.Graph.simultaneous_ordered
#print axioms Rainbow.Graph.simultaneous_ordered
#check Rainbow.Graph.ordered_upper
#print axioms Rainbow.Graph.ordered_upper
#check Rainbow.Graph.ordered_threshold
#print axioms Rainbow.Graph.ordered_threshold
#check Rainbow.Canopy.simultaneous
#print axioms Rainbow.Canopy.simultaneous
#check Rainbow.Canopy.matching
#print axioms Rainbow.Canopy.matching
#check Rainbow.Canopy.scales
#print axioms Rainbow.Canopy.scales
#check Rainbow.Canopy.gap
#print axioms Rainbow.Canopy.gap
#check Rainbow.Ports.simultaneous
#print axioms Rainbow.Ports.simultaneous
#check Rainbow.Ports.bound
#print axioms Rainbow.Ports.bound
#check Rainbow.Ports.below
#print axioms Rainbow.Ports.below
#check Rainbow.Ports.exclusive
#print axioms Rainbow.Ports.exclusive
#check Rainbow.Ports.necessary
#print axioms Rainbow.Ports.necessary
#check Rainbow.Long.seventh_pow
#print axioms Rainbow.Long.seventh_pow
#check Rainbow.Long.eighth_eq
#print axioms Rainbow.Long.eighth_eq
#check Rainbow.Long.seventh_one
#print axioms Rainbow.Long.seventh_one
#check Rainbow.Long.marked6
#print axioms Rainbow.Long.marked6
#check Rainbow.Hinge.laws
#print axioms Rainbow.Hinge.laws
#check Rainbow.Hinge.two_tree_laws
#print axioms Rainbow.Hinge.two_tree_laws
#check Rainbow.Hinge.maximum_laws
#print axioms Rainbow.Hinge.maximum_laws
#check Rainbow.ChainRate.extend_packets
#print axioms Rainbow.ChainRate.extend_packets
#check Rainbow.ChainRate.plan
#print axioms Rainbow.ChainRate.plan
#check Rainbow.Book.extend
#print axioms Rainbow.Book.extend
#check Rainbow.Book.transversal
#print axioms Rainbow.Book.transversal
#check Rainbow.Book.spine_cover
#print axioms Rainbow.Book.spine_cover
#check Rainbow.Book.crossing
#print axioms Rainbow.Book.crossing
#check Rainbow.ChainRate.rim
#print axioms Rainbow.ChainRate.rim
#check Rainbow.Nested.initial
#print axioms Rainbow.Nested.initial
#check Rainbow.Nested.paint
#print axioms Rainbow.Nested.paint
#check Rainbow.Long.setup
#print axioms Rainbow.Long.setup
#check Rainbow.Long.paint6
#print axioms Rainbow.Long.paint6
#check Rainbow.Unequal.construct
#print axioms Rainbow.Unequal.construct
#check Rainbow.Unequal.transport
#print axioms Rainbow.Unequal.transport
#check Rainbow.Book.paint_mass
#print axioms Rainbow.Book.paint_mass
#check Rainbow.Book.paired
#print axioms Rainbow.Book.paired
#check Rainbow.Canopy.broaden
#print axioms Rainbow.Canopy.broaden
#check Rainbow.Canopy.fork
#print axioms Rainbow.Canopy.fork
#check Rainbow.Canopy.initial
#print axioms Rainbow.Canopy.initial
#check Rainbow.Canopy.pin
#print axioms Rainbow.Canopy.pin
#check Rainbow.Canopy.colours
#print axioms Rainbow.Canopy.colours
#check Rainbow.Canopy.few_colours
#print axioms Rainbow.Canopy.few_colours
#check Rainbow.Canopy.space_size
#print axioms Rainbow.Canopy.space_size
#check Rainbow.Canopy.base
#print axioms Rainbow.Canopy.base
#check Rainbow.Book.pay
#print axioms Rainbow.Book.pay
#check Rainbow.Book.row_ok
#print axioms Rainbow.Book.row_ok
#check Rainbow.Book.collect
#print axioms Rainbow.Book.collect
#check Rainbow.Nested.bill_next
#print axioms Rainbow.Nested.bill_next
#check Rainbow.Nested.units
#print axioms Rainbow.Nested.units
#check Rainbow.Nested.addRows
#print axioms Rainbow.Nested.addRows
#check Rainbow.Nested.stack
#print axioms Rainbow.Nested.stack
#check Rainbow.Nested.core
#print axioms Rainbow.Nested.core
#check Rainbow.Nested.safe
#print axioms Rainbow.Nested.safe
#check Rainbow.low
#print axioms Rainbow.low
#check Rainbow.core_loss
#print axioms Rainbow.core_loss
#check Rainbow.peel
#print axioms Rainbow.peel
#check Rainbow.Gluing.turn_vertices
#print axioms Rainbow.Gluing.turn_vertices
#check Rainbow.Gluing.weaken
#print axioms Rainbow.Gluing.weaken
#check Rainbow.Gluing.rich_turn
#print axioms Rainbow.Gluing.rich_turn
#check Rainbow.Gluing.info
#print axioms Rainbow.Gluing.info
#check Rainbow.Gluing.place
#print axioms Rainbow.Gluing.place
#check Rainbow.grow_ratio
#print axioms Rainbow.grow_ratio
#check Rainbow.Link84.View.early_tip
#print axioms Rainbow.Link84.View.early_tip
#check Rainbow.Link84.View.right_of_second
#print axioms Rainbow.Link84.View.right_of_second
#check Rainbow.Link84.View.full
#print axioms Rainbow.Link84.View.full
#check Rainbow.Link84.View.heavy_edge
#print axioms Rainbow.Link84.View.heavy_edge
#check Rainbow.Link84.View.no_test
#print axioms Rainbow.Link84.View.no_test
#check Rainbow.Ports.pull
#print axioms Rainbow.Ports.pull
#check Rainbow.Canopy.fourth
#print axioms Rainbow.Canopy.fourth
#check Rainbow.Canopy.forcing
#print axioms Rainbow.Canopy.forcing
#check Rainbow.Realization.glue_sym
#print axioms Rainbow.Realization.glue_sym
#check Rainbow.Realization.glue_mass
#print axioms Rainbow.Realization.glue_mass
#check Rainbow.Realization.glue_cycle
#print axioms Rainbow.Realization.glue_cycle
#check Rainbow.Realization.on_set
#print axioms Rainbow.Realization.on_set
#check Rainbow.realize
#print axioms Rainbow.realize
#check Rainbow.Hinge.recognize
#print axioms Rainbow.Hinge.recognize
#check Rainbow.Hinge.handle_order
#print axioms Rainbow.Hinge.handle_order
#check Rainbow.Hinge.bottleneck_order
#print axioms Rainbow.Hinge.bottleneck_order
#check Rainbow.Rectangle.mem_live
#print axioms Rainbow.Rectangle.mem_live
#check Rainbow.Rectangle.total_live
#print axioms Rainbow.Rectangle.total_live
#check Rainbow.Rectangle.debit
#print axioms Rainbow.Rectangle.debit
#check Rainbow.Rectangle.fill
#print axioms Rainbow.Rectangle.fill
#check Rainbow.Canopy.short_order
#print axioms Rainbow.Canopy.short_order
#check Rainbow.Canopy.reduction
#print axioms Rainbow.Canopy.reduction
#check Rainbow.Core88.remote
#print axioms Rainbow.Core88.remote
#check Rainbow.Core88.Sends.ends
#print axioms Rainbow.Core88.Sends.ends
#check Rainbow.Core88.Scene.receive
#print axioms Rainbow.Core88.Scene.receive
#check Rainbow.Core88.Scene.from_heavy
#print axioms Rainbow.Core88.Scene.from_heavy
#check Rainbow.Core88.Scene.forced
#print axioms Rainbow.Core88.Scene.forced
#check Rainbow.Core88.Scene.clash
#print axioms Rainbow.Core88.Scene.clash
#check Rainbow.Core88.jam_blocks
#print axioms Rainbow.Core88.jam_blocks
#check Rainbow.Gem.reserve
#print axioms Rainbow.Gem.reserve
#check Rainbow.Cuts.packets_commute
#print axioms Rainbow.Cuts.packets_commute
#check Rainbow.Cuts.with_ready
#print axioms Rainbow.Cuts.with_ready
#check Rainbow.Cuts.packet_progress
#print axioms Rainbow.Cuts.packet_progress
#check Rainbow.Cuts.grow_packets
#print axioms Rainbow.Cuts.grow_packets
#check Rainbow.Cuts.trim_packets
#print axioms Rainbow.Cuts.trim_packets
#check Rainbow.Cuts.reserve_packets
#print axioms Rainbow.Cuts.reserve_packets
#check Rainbow.Canopy.obstruction_free
#print axioms Rainbow.Canopy.obstruction_free
#check Rainbow.Gem.host_size
#print axioms Rainbow.Gem.host_size
#check Rainbow.Gem.universal_thin
#print axioms Rainbow.Gem.universal_thin
#check Rainbow.Gem.simultaneous
#print axioms Rainbow.Gem.simultaneous
#check Rainbow.Gem.tree_bound
#print axioms Rainbow.Gem.tree_bound
#check Rainbow.Gem.path_bound
#print axioms Rainbow.Gem.path_bound
#check Rainbow.deep_sub
#print axioms Rainbow.deep_sub
#check Rainbow.deep_loss
#print axioms Rainbow.deep_loss
#check Rainbow.step_out
#print axioms Rainbow.step_out
#check Rainbow.return_path
#print axioms Rainbow.return_path
#check Rainbow.seed
#print axioms Rainbow.seed
#check Rainbow.return_forced
#print axioms Rainbow.return_forced
#check Rainbow.square_low
#print axioms Rainbow.square_low
#check Rainbow.Canopy.Grown.apex
#print axioms Rainbow.Canopy.Grown.apex
#check Rainbow.Canopy.rooted
#print axioms Rainbow.Canopy.rooted
#check Rainbow.Canopy.Grown.constant
#print axioms Rainbow.Canopy.Grown.constant
#check Rainbow.Canopy.place
#print axioms Rainbow.Canopy.place
#check Rainbow.Canopy.lower
#print axioms Rainbow.Canopy.lower
#check Rainbow.Unequal.assign
#print axioms Rainbow.Unequal.assign
#check Rainbow.Unequal.rows
#print axioms Rainbow.Unequal.rows
#check Rainbow.Cone.saturation
#print axioms Rainbow.Cone.saturation
#check Rainbow.ChainRate.regular
#print axioms Rainbow.ChainRate.regular
#check Rainbow.ChainRate.Regular.cube
#print axioms Rainbow.ChainRate.Regular.cube
#check Rainbow.ChainRate.Regular.log_bound
#print axioms Rainbow.ChainRate.Regular.log_bound
#check Rainbow.ChainRate.formula
#print axioms Rainbow.ChainRate.formula
#check Rainbow.ChainRate.Regular.one
#print axioms Rainbow.ChainRate.Regular.one
#check Rainbow.Core88.first_gap
#print axioms Rainbow.Core88.first_gap
#check Rainbow.Core88.second_gap
#print axioms Rainbow.Core88.second_gap
#check Rainbow.Core88.third_gap
#print axioms Rainbow.Core88.third_gap
#check Rainbow.Core88.fourth_gap
#print axioms Rainbow.Core88.fourth_gap
#check Rainbow.Core88.last_gap
#print axioms Rainbow.Core88.last_gap
#check Rainbow.Core88.ordered
#print axioms Rainbow.Core88.ordered
#check Rainbow.Nested.outside
#print axioms Rainbow.Nested.outside
#check Rainbow.Nested.schedule
#print axioms Rainbow.Nested.schedule
#check Rainbow.Link84.high_loss
#print axioms Rainbow.Link84.high_loss
#check Rainbow.Link84.all_local
#print axioms Rainbow.Link84.all_local
#check Rainbow.Long.safe6
#print axioms Rainbow.Long.safe6
#check Rainbow.Long.outside6
#print axioms Rainbow.Long.outside6
#check Rainbow.Long.schedule6
#print axioms Rainbow.Long.schedule6
#check Rainbow.Core88.new_low
#print axioms Rainbow.Core88.new_low
#check Rainbow.Core88.new_high
#print axioms Rainbow.Core88.new_high
#check Rainbow.Core88.strict
#print axioms Rainbow.Core88.strict
#check Rainbow.Core88.first_failure
#print axioms Rainbow.Core88.first_failure
#check Rainbow.Core88.seven_ceiling
#print axioms Rainbow.Core88.seven_ceiling
#check Rainbow.Core88.seven_bound
#print axioms Rainbow.Core88.seven_bound
#check Rainbow.Core88.seven_floor
#print axioms Rainbow.Core88.seven_floor
#check Rainbow.Core88.seven_exact
#print axioms Rainbow.Core88.seven_exact
#check Rainbow.Core88.retained
#print axioms Rainbow.Core88.retained
#check Rainbow.Canopy.reduce_shape
#print axioms Rainbow.Canopy.reduce_shape
#check Rainbow.Core88.Ladder.large
#print axioms Rainbow.Core88.Ladder.large
#check Rainbow.Core88.Ladder.missed
#print axioms Rainbow.Core88.Ladder.missed
#check Rainbow.Core88.Ladder.family
#print axioms Rainbow.Core88.Ladder.family
#check Rainbow.Core88.sharp
#print axioms Rainbow.Core88.sharp
#check Rainbow.Book.Touch.flip
#print axioms Rainbow.Book.Touch.flip
#check Rainbow.Book.no_three
#print axioms Rainbow.Book.no_three
#check Rainbow.Book.paint_sym
#print axioms Rainbow.Book.paint_sym
#check Rainbow.Book.protected_paint
#print axioms Rainbow.Book.protected_paint
#check Rainbow.Book.shifted_harmonic
#print axioms Rainbow.Book.shifted_harmonic
#check Rainbow.witness
#print axioms Rainbow.witness
#check Rainbow.square_witness
#print axioms Rainbow.square_witness
#check Rainbow.simultaneous
#print axioms Rainbow.simultaneous
#check Rainbow.Gem.v_small
#print axioms Rainbow.Gem.v_small
#check Rainbow.Gem.v_bound
#print axioms Rainbow.Gem.v_bound
#check Rainbow.Gem.slots
#print axioms Rainbow.Gem.slots
#check Rainbow.Link84.rename_grown
#print axioms Rainbow.Link84.rename_grown
#check Rainbow.Link84.small
#print axioms Rainbow.Link84.small
#check Rainbow.SmallTrees.small_isos
#print axioms Rainbow.SmallTrees.small_isos
#check Rainbow.SmallTrees.not_iso
#print axioms Rainbow.SmallTrees.not_iso
#check Rainbow.SmallTrees.book_twoTree
#print axioms Rainbow.SmallTrees.book_twoTree
#check Rainbow.SmallTrees.square_twoTree
#print axioms Rainbow.SmallTrees.square_twoTree
#check Rainbow.SmallTrees.iso_threshold
#print axioms Rainbow.SmallTrees.iso_threshold
#check Rainbow.SmallTrees.edge_infinite
#print axioms Rainbow.SmallTrees.edge_infinite
#check Rainbow.SmallTrees.small_threshold
#print axioms Rainbow.SmallTrees.small_threshold
#check Rainbow.SmallTrees.large_copy
#print axioms Rainbow.SmallTrees.large_copy
#check Rainbow.SmallTrees.square_copy
#print axioms Rainbow.SmallTrees.square_copy
#check Rainbow.Gem.thin_map
#print axioms Rainbow.Gem.thin_map
#check Rainbow.Gem.thin_grow
#print axioms Rainbow.Gem.thin_grow
#check Rainbow.Gem.available
#print axioms Rainbow.Gem.available
#check Rainbow.Gem.groups
#print axioms Rainbow.Gem.groups
#check Rainbow.Gem.thin_paint
#print axioms Rainbow.Gem.thin_paint
#check Rainbow.Gem.edge_bound
#print axioms Rainbow.Gem.edge_bound
#check Rainbow.Gem.no_gem
#print axioms Rainbow.Gem.no_gem
#check Rainbow.Gem.no_book
#print axioms Rainbow.Gem.no_book
#check Rainbow.Book.count_same
#print axioms Rainbow.Book.count_same
#check Rainbow.Book.row_palette
#print axioms Rainbow.Book.row_palette
#check Rainbow.Book.few_light
#print axioms Rainbow.Book.few_light
#check Rainbow.Book.small_row
#print axioms Rainbow.Book.small_row
#check Rainbow.Book.mem_sel
#print axioms Rainbow.Book.mem_sel
#check Rainbow.Book.all_count
#print axioms Rainbow.Book.all_count
#check Rainbow.Book.smaller
#print axioms Rainbow.Book.smaller
#check Rainbow.Book.split_count
#print axioms Rainbow.Book.split_count
#check Rainbow.Book.swap_count
#print axioms Rainbow.Book.swap_count
#check Rainbow.Book.times
#print axioms Rainbow.Book.times
#check Rainbow.Book.below
#print axioms Rainbow.Book.below
#check Rainbow.Book.by_label
#print axioms Rainbow.Book.by_label
#check Rainbow.Book.freq_sum
#print axioms Rainbow.Book.freq_sum
#check Rainbow.Book.mem_pop
#print axioms Rainbow.Book.mem_pop
#check Rainbow.Book.pop_bound
#print axioms Rainbow.Book.pop_bound
#check Rainbow.Book.total_rows
#print axioms Rainbow.Book.total_rows
#check Rainbow.Book.both
#print axioms Rainbow.Book.both
#check Rainbow.Graph.part_acyclic
#print axioms Rainbow.Graph.part_acyclic
#check Rainbow.Graph.copy_split_one
#print axioms Rainbow.Graph.copy_split_one
#check Rainbow.Sparse.used
#print axioms Rainbow.Sparse.used
#check Rainbow.Sparse.room
#print axioms Rainbow.Sparse.room
#check Rainbow.fresh
#print axioms Rainbow.fresh
#check Rainbow.next_trail
#print axioms Rainbow.next_trail
#check Rainbow.Sparse.path
#print axioms Rainbow.Sparse.path
#check Rainbow.collision
#print axioms Rainbow.collision
#check Rainbow.Sparse.cycle
#print axioms Rainbow.Sparse.cycle
#check Rainbow.big_star
#print axioms Rainbow.big_star
#check Rainbow.Long.units
#print axioms Rainbow.Long.units
#check Rainbow.Long.add6
#print axioms Rainbow.Long.add6
#check Rainbow.Long.stack6
#print axioms Rainbow.Long.stack6
#check Rainbow.Long.start6
#print axioms Rainbow.Long.start6
#check Rainbow.Gluing.page_flip
#print axioms Rainbow.Gluing.page_flip
#check Rainbow.Gluing.rich_flip
#print axioms Rainbow.Gluing.rich_flip
#check Rainbow.Gluing.lists_of_failure
#print axioms Rainbow.Gluing.lists_of_failure
#check Rainbow.Gluing.forcing
#print axioms Rainbow.Gluing.forcing
#check Rainbow.RingIn.copy
#print axioms Rainbow.RingIn.copy
#check Rainbow.family_budget
#print axioms Rainbow.family_budget
#check Rainbow.pseudoforest_divisor
#print axioms Rainbow.pseudoforest_divisor
#check Rainbow.pseudoforest_lower
#print axioms Rainbow.pseudoforest_lower
#check Rainbow.square_lower
#print axioms Rainbow.square_lower
#check Rainbow.cyclic_upper
#print axioms Rainbow.cyclic_upper
#check Rainbow.pseudoforest_threshold
#print axioms Rainbow.pseudoforest_threshold
#check Rainbow.cycle_threshold
#print axioms Rainbow.cycle_threshold
#check Rainbow.square_threshold
#print axioms Rainbow.square_threshold
#check Rainbow.Core88.finite_host
#print axioms Rainbow.Core88.finite_host
#check Rainbow.Core88.extends_old
#print axioms Rainbow.Core88.extends_old
#check Rainbow.Core88.simultaneous
#print axioms Rainbow.Core88.simultaneous
#check Rainbow.Core88.upper
#print axioms Rainbow.Core88.upper
#check Rainbow.Core88.rounded
#print axioms Rainbow.Core88.rounded
#check Rainbow.Core88.exact_order
#print axioms Rainbow.Core88.exact_order
#check Rainbow.Core88.cone_law
#print axioms Rainbow.Core88.cone_law
#check Rainbow.Book.bright_size
#print axioms Rainbow.Book.bright_size
#check Rainbow.Book.cap_many
#print axioms Rainbow.Book.cap_many
#check Rainbow.Book.star_fiber
#print axioms Rainbow.Book.star_fiber
#check Rainbow.Book.short_lists
#print axioms Rainbow.Book.short_lists
#check Rainbow.Book.unlisted
#print axioms Rainbow.Book.unlisted
#check Rainbow.Core88.trace_of_copy
#print axioms Rainbow.Core88.trace_of_copy
#check Rainbow.Core88.clear_of_layers
#print axioms Rainbow.Core88.clear_of_layers
#check Rainbow.Core88.assignment
#print axioms Rainbow.Core88.assignment
#check Rainbow.mem_vert
#print axioms Rainbow.mem_vert
#check Rainbow.mem_link
#print axioms Rainbow.mem_link
#check Rainbow.verts_le
#print axioms Rainbow.verts_le
#check Rainbow.links_le
#print axioms Rainbow.links_le
#check Rainbow.Trail.start
#print axioms Rainbow.Trail.start
#check Rainbow.snoc_old
#print axioms Rainbow.snoc_old
#check Rainbow.snoc_last
#print axioms Rainbow.snoc_last
#check Rainbow.add_inj
#print axioms Rainbow.add_inj
#check Rainbow.Trail.diff_snoc
#print axioms Rainbow.Trail.diff_snoc
#check Rainbow.Trail.step
#print axioms Rainbow.Trail.step
#check Rainbow.Trail.close
#print axioms Rainbow.Trail.close
#check Rainbow.verts_snoc
#print axioms Rainbow.verts_snoc
#check Rainbow.links_snoc
#print axioms Rainbow.links_snoc
#check Rainbow.Trail.clean
#print axioms Rainbow.Trail.clean
#check Rainbow.RingIn.mono
#print axioms Rainbow.RingIn.mono
#check Rainbow.Book.not_small
#print axioms Rainbow.Book.not_small
#check Rainbow.Book.three_choices
#print axioms Rainbow.Book.three_choices
#check Rainbow.Book.transfer
#print axioms Rainbow.Book.transfer
#check Rainbow.Link84.exclude
#print axioms Rainbow.Link84.exclude
#check Rainbow.Link84.simultaneous
#print axioms Rainbow.Link84.simultaneous
#check Rainbow.Link84.upper
#print axioms Rainbow.Link84.upper
#check Rainbow.Link84.transfer
#print axioms Rainbow.Link84.transfer
#check Rainbow.Link84.drop
#print axioms Rainbow.Link84.drop
#check Rainbow.Book.one_page
#print axioms Rainbow.Book.one_page
#check Rainbow.Book.separation
#print axioms Rainbow.Book.separation
#check Rainbow.Hinge.cover_pairs
#print axioms Rainbow.Hinge.cover_pairs
#check Rainbow.Core88.unique_toll
#print axioms Rainbow.Core88.unique_toll
#check Rainbow.Core88.toll_bound
#print axioms Rainbow.Core88.toll_bound
#check Rainbow.Hinge.info
#print axioms Rainbow.Hinge.info
#check Rainbow.Hinge.place
#print axioms Rainbow.Hinge.place
#check Rainbow.Hinge.simultaneous
#print axioms Rainbow.Hinge.simultaneous
#check Rainbow.Hinge.criterion
#print axioms Rainbow.Hinge.criterion
#check Rainbow.Unequal.debit
#print axioms Rainbow.Unequal.debit
#check Rainbow.Link84.induced
#print axioms Rainbow.Link84.induced
#check Rainbow.Link84.trigger
#print axioms Rainbow.Link84.trigger
#check Rainbow.Link84.strict
#print axioms Rainbow.Link84.strict
#check Rainbow.Link84.extend_at
#print axioms Rainbow.Link84.extend_at
#check Rainbow.Link84.every_cone
#print axioms Rainbow.Link84.every_cone
#check Rainbow.Link84.every_middle
#print axioms Rainbow.Link84.every_middle
#check Rainbow.Cuts.parameters
#print axioms Rainbow.Cuts.parameters
#check Rainbow.upper
#print axioms Rainbow.upper
#check Rainbow.Nested.fifth_pow
#print axioms Rainbow.Nested.fifth_pow
#check Rainbow.Nested.sixth_eq
#print axioms Rainbow.Nested.sixth_eq
#check Rainbow.Nested.fifth_one
#print axioms Rainbow.Nested.fifth_one
#check Rainbow.Nested.marked
#print axioms Rainbow.Nested.marked
#check Rainbow.Cuts.refund
#print axioms Rainbow.Cuts.refund
#check Rainbow.Cuts.spent
#print axioms Rainbow.Cuts.spent
#check Rainbow.Cuts.afford
#print axioms Rainbow.Cuts.afford
#check Rainbow.Cuts.splitCut
#print axioms Rainbow.Cuts.splitCut
#check Rainbow.Cuts.star
#print axioms Rainbow.Cuts.star
#check Rainbow.Cuts.pull
#print axioms Rainbow.Cuts.pull
#check Rainbow.Cuts.pullMany
#print axioms Rainbow.Cuts.pullMany
#check Rainbow.Cuts.base
#print axioms Rainbow.Cuts.base
#check Rainbow.Cuts.emptyReady
#print axioms Rainbow.Cuts.emptyReady
#check Rainbow.Cuts.manyZero
#print axioms Rainbow.Cuts.manyZero
#check Rainbow.Cuts.manyOne
#print axioms Rainbow.Cuts.manyOne
#check Rainbow.Cuts.stepEdges
#print axioms Rainbow.Cuts.stepEdges
#check Rainbow.Cuts.twice
#print axioms Rainbow.Cuts.twice
#check Rainbow.Cuts.cross
#print axioms Rainbow.Cuts.cross
#check Rainbow.Cuts.least
#print axioms Rainbow.Cuts.least
#check Rainbow.Cuts.clusters
#print axioms Rainbow.Cuts.clusters
#check Rainbow.Cuts.stars
#print axioms Rainbow.Cuts.stars
#check Rainbow.Cuts.grow
#print axioms Rainbow.Cuts.grow
#check Rainbow.Cuts.mass_le
#print axioms Rainbow.Cuts.mass_le
#check Rainbow.Cuts.total_le
#print axioms Rainbow.Cuts.total_le
#check Rainbow.Cuts.mass_spend
#print axioms Rainbow.Cuts.mass_spend
#check Rainbow.Cuts.stillLarge
#print axioms Rainbow.Cuts.stillLarge
#check Rainbow.Cuts.trim
#print axioms Rainbow.Cuts.trim
#check Rainbow.Cuts.reserve
#print axioms Rainbow.Cuts.reserve
#check Rainbow.Cuts.exactOrder
#print axioms Rainbow.Cuts.exactOrder
#check Rainbow.Cuts.extend
#print axioms Rainbow.Cuts.extend
#check Rainbow.Cuts.save
#print axioms Rainbow.Cuts.save
#check Rainbow.Cuts.progress
#print axioms Rainbow.Cuts.progress
#check Rainbow.Cuts.splitSize
#print axioms Rainbow.Cuts.splitSize
#check Rainbow.ChainRate.width
#print axioms Rainbow.ChainRate.width

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Rainbow).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
