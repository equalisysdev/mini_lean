/-
Copyright (c) 2026 Théodore ROY-PARVULESCU. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore ROY-PARVULESCU
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Tactic

/-!
# First Lean proofs

Here you will find my first ever lean proofs so don't expect anything particullarly
interesting, useful, or that is not in Mathlib since I am just doing that to learn the
language

## Proofs in this file

A) Basic proofs
- 0. One is one
- 1. Squared number is positive

B) Sequences
- 0. Any arithmetic sequence with reason != 0 diverges

-/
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



-- Any arithmetic sequence
public noncomputable def arithmetic_u_n (n d : ℕ) (u_0 : ℝ) : ℝ :=
  (n * d : ℝ) + u_0



-- For all arithmetic sequences U_n with reason q > 0
-- Let's prove the lim is +infinity

open Filter

lemma arithmetic_seq_pos_reason_diverges (d : ℕ) (u_0 : ℝ) (hd : d > 0) :
    Tendsto (fun n : ℕ => arithmetic_u_n n d u_0) atTop atTop := by
  rw [tendsto_atTop_atTop]
  sorry
