/-
Copyright (c) 2026 Théodore ROY-PARVULESCU. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore ROY-PARVULESCU
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.emptyLine false

-- Define any positive arithmetic sequence
noncomputable def u_n (n q : ℕ) (u_0 : ℝ) : ℝ :=
  (q * n : ℝ) + u_0

-- Define any positive arithmetic sequence
noncomputable def u_n_neg (n : ℕ) (q : ℤ) (u_0 : ℝ) : ℝ :=
  ((q * (n : ℤ) : ℤ) : ℝ) + u_0


open Filter

-- 1a) ∀ q > 0 lim(U_n) = +\infty
lemma arithmetic_seq_pos_reason_diverges (q : ℕ) (u_0 : ℝ) (hq : q > 0) :
    Tendsto (fun n : ℕ => u_n n q u_0) atTop atTop := by
  rw [tendsto_atTop_atTop]

  -- we introduce a b variable
  intro b

  -- we note that we have q > 0
  have hq_pos: (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq

  -- we get a k > ((b - u_0) / q : ℝ) using the "there exists a natural number greater than" lemma
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - u_0) / q : ℝ)

  -- we're then breaking the original goal into subgoals.
  -- we prove the ∀ a ≥ k part but let the (b ≤ u_n n q u_0) question open
  refine ⟨k, fun n hn => ?_⟩

  -- we prove that n is real
  have hn_real : (k : ℝ) <= (n : ℝ) := by exact_mod_cast hn

  have hprod : (b - u_0) / (q : ℝ) < (n : ℝ) := lt_of_lt_of_le hk hn_real

  -- transform the hmul division into a multiplication
  have hmul : b - u_0 < (n : ℝ) * (q : ℝ) := (div_lt_iff₀ hq_pos).mp hprod

  -- casts the natural n*q to a real
  have hcast : ((q * n : ℕ) : ℝ) = (q : ℝ) * (n : ℝ) := by push_cast; ring

  -- applies our haves to u_n
  dsimp [u_n]
  linarith




-- 1b) ∀ q < 0 lim(U_n) = -\infty
theorem arithmetic_seq_neg_reason_diverges (q : ℤ) (u_0 : ℝ) (hq : q < 0) :
    Tendsto (fun n : ℕ => u_n_neg n q u_0) atTop atBot := by
  rw [tendsto_atTop_atBot]

  intro b

  have hq_neg : (0 : ℝ) > (q : ℝ) := by exact_mod_cast hq

  obtain ⟨k, hk⟩ := exists_nat_gt ((b - u_0) / (q : ℝ))

  refine ⟨k, fun n hn => ?_⟩

  have hn_real : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn

  have hlt : (b - u_0) / (q : ℝ) < (n : ℝ) := lt_of_lt_of_le hk hn_real

  have hmul : (n : ℝ) * (q : ℝ) < ((b - u_0) / (q : ℝ)) * (q : ℝ) :=
    mul_lt_mul_of_neg_right hlt hq_neg

  have hdiv : ((b - u_0) / (q : ℝ)) * (q : ℝ) = b - u_0 :=
    div_mul_cancel₀ (b - u_0) hq_neg.ne

  have hcast : ((q * (n : ℤ) : ℤ) : ℝ) = (q : ℝ) * (n : ℝ) := by push_cast; ring

  rw [hdiv] at hmul
  dsimp [u_n_neg]
  rw [hcast]
  linarith
