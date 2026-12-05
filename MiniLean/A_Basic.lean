/-
Copyright (c) 2026 Théodore ROY-PARVULESCU. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore ROY-PARVULESCU
-/

import Mathlib.Topology.Instances.Real.Lemmas

set_option linter.style.header false
set_option linter.style.emptyLine false


---- A) BASIC PROOFS ----

-- Proof A0: 1 = 1
public theorem one_is_one : 1 = 1:= by rfl;


-- Proof A1: ∀ x ∈ ℝ: x²>=0
public theorem sqared_nonneg (x : ℝ) : x^2 >= 0 := by
  rcases lt_trichotomy x 0 with h | h | h
  · -- Case 1: x < 0

    -- hneg is an proves h < 0 <=> 0 < -x
    -- mpr h transforms h : x < 0 into 0 < -x
    have hneg : 0 < -x := neg_pos.mpr h

    -- hsq is an expression for (-x) * (-x)
    -- mul_nonneg takes two x <= 0 proofs and proves their product is >= 0
    -- hneg.le means "transform h < 0 to h <= 0" (*L*ess than or *E*equal)
    have hsq : 0 <= (-x) * (-x):= mul_nonneg hneg.le hneg.le

    -- compares our (-x) * (-x) against our hsq proof
    calc
      (0 : ℝ) <= (-x) * (-x) := hsq
      _ = x ^ 2 := by ring


  · -- Case 2: x = 0
    -- rewrites x ^ 2 >= 0 with x = h = 0 to 0 ^ 2 >= 0 which is true
    rw[h]
    norm_num -- simply evaluates the concrete inequality


  · -- Case 3: x > 0
    exact mul_nonneg h.le h.le |>.trans_eq (by ring)
