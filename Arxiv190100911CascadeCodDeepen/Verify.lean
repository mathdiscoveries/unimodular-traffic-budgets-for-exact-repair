/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Arxiv190100911CascadeCodDeepen

/-!
# Axioms of the theorems

The compared theorems come first, then the definitions and every other public theorem of the library,
module by module.
-/

#print axioms Arxiv190100911CascadeCodDeepen.group_budget_iff_totallyUnimodular
#print axioms Arxiv190100911CascadeCodDeepen.totallyUnimodular_iff_achievable_iff_conditions
#print axioms Arxiv190100911CascadeCodDeepen.integral_data_layers
#print axioms Arxiv190100911CascadeCodDeepen.rational_data_layers
#print axioms Arxiv190100911CascadeCodDeepen.exists_rational_not_achievable
#print axioms Arxiv190100911CascadeCodDeepen.conditions_of_achievable
#print axioms Arxiv190100911CascadeCodDeepen.layerSuperposition_exists_and_measures

/-! `Defs.lean` -/

#print axioms Arxiv190100911CascadeCodDeepen.ExactRepairCode
#print axioms Arxiv190100911CascadeCodDeepen.ExactRepairCode.fileSize
#print axioms Arxiv190100911CascadeCodDeepen.ExactRepairCode.traffic
#print axioms Arxiv190100911CascadeCodDeepen.Achievable
#print axioms Arxiv190100911CascadeCodDeepen.TrafficBound
#print axioms Arxiv190100911CascadeCodDeepen.Conditions
#print axioms Arxiv190100911CascadeCodDeepen.incidence
#print axioms Arxiv190100911CascadeCodDeepen.LayerFile
#print axioms Arxiv190100911CascadeCodDeepen.IsLayerSuperposition

/-! `Entropy.lean` -/

#print axioms Arxiv190100911CascadeCodDeepen.Det
#print axioms Arxiv190100911CascadeCodDeepen.cls
#print axioms Arxiv190100911CascadeCodDeepen.ent
#print axioms Arxiv190100911CascadeCodDeepen.condEnt
#print axioms Arxiv190100911CascadeCodDeepen.IsPush
#print axioms Arxiv190100911CascadeCodDeepen.ite_iff
#print axioms Arxiv190100911CascadeCodDeepen.cls_eq_sum
#print axioms Arxiv190100911CascadeCodDeepen.cls_congr
#print axioms Arxiv190100911CascadeCodDeepen.cls_eq_of_eq
#print axioms Arxiv190100911CascadeCodDeepen.ent_congr
#print axioms Arxiv190100911CascadeCodDeepen.condEnt_congr
#print axioms Arxiv190100911CascadeCodDeepen.cls_pos
#print axioms Arxiv190100911CascadeCodDeepen.cls_le
#print axioms Arxiv190100911CascadeCodDeepen.ent_mono
#print axioms Arxiv190100911CascadeCodDeepen.condEnt_nonneg
#print axioms Arxiv190100911CascadeCodDeepen.sum_class_le_one
#print axioms Arxiv190100911CascadeCodDeepen.sum_product_classes
#print axioms Arxiv190100911CascadeCodDeepen.ent_submodular
#print axioms Arxiv190100911CascadeCodDeepen.condEnt_anti
#print axioms Arxiv190100911CascadeCodDeepen.ent_const
#print axioms Arxiv190100911CascadeCodDeepen.condEnt_le_ent
#print axioms Arxiv190100911CascadeCodDeepen.ent_nonneg
#print axioms Arxiv190100911CascadeCodDeepen.ent_le_log_card
#print axioms Arxiv190100911CascadeCodDeepen.IsPush.sum_comp
#print axioms Arxiv190100911CascadeCodDeepen.IsPush.sum_ite
#print axioms Arxiv190100911CascadeCodDeepen.isPush_id
#print axioms Arxiv190100911CascadeCodDeepen.IsPush.comp
#print axioms Arxiv190100911CascadeCodDeepen.IsPush.cls_comp
#print axioms Arxiv190100911CascadeCodDeepen.IsPush.ent_comp
#print axioms Arxiv190100911CascadeCodDeepen.IsPush.condEnt_comp
#print axioms Arxiv190100911CascadeCodDeepen.sum_pairs
#print axioms Arxiv190100911CascadeCodDeepen.exists_copy

/-! `OrderedRepair.lean` -/

#print axioms Arxiv190100911CascadeCodDeepen.res
#print axioms Arxiv190100911CascadeCodDeepen.res_eq_iff
#print axioms Arxiv190100911CascadeCodDeepen.exists_extension
#print axioms Arxiv190100911CascadeCodDeepen.sum_telescope
#print axioms Arxiv190100911CascadeCodDeepen.condEnt_chain
#print axioms Arxiv190100911CascadeCodDeepen.condEnt_le_messages
#print axioms Arxiv190100911CascadeCodDeepen.ordered_repair

/-! `Necessity.lean` -/

#print axioms Arxiv190100911CascadeCodDeepen.ent_res_le_sum
#print axioms Arxiv190100911CascadeCodDeepen.ent_uniform
#print axioms Arxiv190100911CascadeCodDeepen.ordered_repair_code
#print axioms Arxiv190100911CascadeCodDeepen.subset_repair_code
#print axioms Arxiv190100911CascadeCodDeepen.code_bounds
#print axioms Arxiv190100911CascadeCodDeepen.limit_of_achievable

/-! `Layers.lean` -/

#print axioms Arxiv190100911CascadeCodDeepen.layer_repair
#print axioms Arxiv190100911CascadeCodDeepen.layer_card
#print axioms Arxiv190100911CascadeCodDeepen.exists_layerSuperposition
#print axioms Arxiv190100911CascadeCodDeepen.sum_pairs_layer

/-! `Rounding.lean` -/

#print axioms Arxiv190100911CascadeCodDeepen.exists_det_ne_zero
#print axioms Arxiv190100911CascadeCodDeepen.exists_integral_rounding
#print axioms Arxiv190100911CascadeCodDeepen.exists_rounding
#print axioms Arxiv190100911CascadeCodDeepen.rounding_bounds
#print axioms Arxiv190100911CascadeCodDeepen.exists_balanced_sets

/-! `Sufficiency.lean` -/

#print axioms Arxiv190100911CascadeCodDeepen.div_bounds
#print axioms Arxiv190100911CascadeCodDeepen.sum_card_inter
#print axioms Arxiv190100911CascadeCodDeepen.exists_common_den
#print axioms Arxiv190100911CascadeCodDeepen.exists_mult_near_int
#print axioms Arxiv190100911CascadeCodDeepen.exists_triangle
#print axioms Arxiv190100911CascadeCodDeepen.exists_integral_data
#print axioms Arxiv190100911CascadeCodDeepen.achievable_of_conditions

/-! `Obstruction.lean` -/

#print axioms Arxiv190100911CascadeCodDeepen.sum_eq_submatrix
#print axioms Arxiv190100911CascadeCodDeepen.exists_fractional_point
#print axioms Arxiv190100911CascadeCodDeepen.one_lt_sum
#print axioms Arxiv190100911CascadeCodDeepen.pairSum
#print axioms Arxiv190100911CascadeCodDeepen.pairSum_insert
#print axioms Arxiv190100911CascadeCodDeepen.pairSum_erase
#print axioms Arxiv190100911CascadeCodDeepen.pairSum_univ
#print axioms Arxiv190100911CascadeCodDeepen.forced_storage
#print axioms Arxiv190100911CascadeCodDeepen.forced_rows
#print axioms Arxiv190100911CascadeCodDeepen.obstruction
#print axioms Arxiv190100911CascadeCodDeepen.phi
#print axioms Arxiv190100911CascadeCodDeepen.le_phi
#print axioms Arxiv190100911CascadeCodDeepen.phi_nonneg
#print axioms Arxiv190100911CascadeCodDeepen.phi_natCast
