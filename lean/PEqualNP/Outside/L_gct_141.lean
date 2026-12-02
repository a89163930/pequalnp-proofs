import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_141

open Set

noncomputable section

def f : ℝ → ℝ := fun x =>
  (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) -
    (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13)

theorem ivt_neg {a b : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : Continuous g)
    (ha : 0 < g a) (hb : g b < 0) : ∃ x ∈ Ioo a b, g x = 0 := by
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Ioo' (le_of_lt hab) hg.continuousOn ⟨hb, ha⟩
  exact ⟨x, hx, hx'⟩

theorem ivt_pos {a b : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : Continuous g)
    (ha : g a < 0) (hb : 0 < g b) : ∃ x ∈ Ioo a b, g x = 0 := by
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Ioo (le_of_lt hab) hg.continuousOn ⟨ha, hb⟩
  exact ⟨x, hx, hx'⟩

theorem hcont : Continuous f := by
  unfold f
  fun_prop

set_option maxHeartbeats 4000000 in
theorem hs0 : 0 < f (61 / 80) := by unfold f; norm_num

set_option maxHeartbeats 4000000 in
theorem hs1 : f (153 / 200) < 0 := by unfold f; norm_num

set_option maxHeartbeats 4000000 in
theorem hs2 : f (177 / 200) < 0 := by unfold f; norm_num

set_option maxHeartbeats 4000000 in
theorem hs3 : 0 < f (71 / 80) := by unfold f; norm_num

set_option maxHeartbeats 4000000 in
theorem hs4 : 0 < f (15 / 16) := by unfold f; norm_num

set_option maxHeartbeats 4000000 in
theorem hs5 : f (47 / 50) < 0 := by unfold f; norm_num

set_option maxHeartbeats 4000000 in
theorem hs6 : f (201 / 200) < 0 := by unfold f; norm_num

set_option maxHeartbeats 4000000 in
theorem hs7 : 0 < f (403 / 400) := by unfold f; norm_num

set_option maxHeartbeats 4000000 in
theorem hs8 : 0 < f (227 / 200) := by unfold f; norm_num

set_option maxHeartbeats 4000000 in
theorem hs9 : f (91 / 80) < 0 := by unfold f; norm_num

set_option maxHeartbeats 4000000 in
theorem hs10 : f (461 / 400) < 0 := by unfold f; norm_num

set_option maxHeartbeats 4000000 in
theorem hs11 : 0 < f (231 / 200) := by unfold f; norm_num

set_option maxHeartbeats 4000000 in
theorem hs12 : 0 < f (463 / 400) := by unfold f; norm_num

set_option maxHeartbeats 4000000 in
theorem hs13 : f (29 / 25) < 0 := by unfold f; norm_num

def r0 : ℝ := Classical.choose (ivt_neg (show (61 / 80 : ℝ) < 153 / 200 by norm_num) hcont hs0 hs1)
def r1 : ℝ := Classical.choose (ivt_pos (show (177 / 200 : ℝ) < 71 / 80 by norm_num) hcont hs2 hs3)
def r2 : ℝ := Classical.choose (ivt_neg (show (15 / 16 : ℝ) < 47 / 50 by norm_num) hcont hs4 hs5)
def r3 : ℝ := Classical.choose (ivt_pos (show (201 / 200 : ℝ) < 403 / 400 by norm_num) hcont hs6 hs7)
def r4 : ℝ := Classical.choose (ivt_neg (show (227 / 200 : ℝ) < 91 / 80 by norm_num) hcont hs8 hs9)
def r5 : ℝ := Classical.choose (ivt_pos (show (461 / 400 : ℝ) < 231 / 200 by norm_num) hcont hs10 hs11)
def r6 : ℝ := Classical.choose (ivt_neg (show (463 / 400 : ℝ) < 29 / 25 by norm_num) hcont hs12 hs13)

theorem b0 : r0 ∈ Ioo (61 / 80 : ℝ) (153 / 200) ∧ f r0 = 0 :=
  Classical.choose_spec (ivt_neg (show (61 / 80 : ℝ) < 153 / 200 by norm_num) hcont hs0 hs1)
theorem b1 : r1 ∈ Ioo (177 / 200 : ℝ) (71 / 80) ∧ f r1 = 0 :=
  Classical.choose_spec (ivt_pos (show (177 / 200 : ℝ) < 71 / 80 by norm_num) hcont hs2 hs3)
theorem b2 : r2 ∈ Ioo (15 / 16 : ℝ) (47 / 50) ∧ f r2 = 0 :=
  Classical.choose_spec (ivt_neg (show (15 / 16 : ℝ) < 47 / 50 by norm_num) hcont hs4 hs5)
theorem b3 : r3 ∈ Ioo (201 / 200 : ℝ) (403 / 400) ∧ f r3 = 0 :=
  Classical.choose_spec (ivt_pos (show (201 / 200 : ℝ) < 403 / 400 by norm_num) hcont hs6 hs7)
theorem b4 : r4 ∈ Ioo (227 / 200 : ℝ) (91 / 80) ∧ f r4 = 0 :=
  Classical.choose_spec (ivt_neg (show (227 / 200 : ℝ) < 91 / 80 by norm_num) hcont hs8 hs9)
theorem b5 : r5 ∈ Ioo (461 / 400 : ℝ) (231 / 200) ∧ f r5 = 0 :=
  Classical.choose_spec (ivt_pos (show (461 / 400 : ℝ) < 231 / 200 by norm_num) hcont hs10 hs11)
theorem b6 : r6 ∈ Ioo (463 / 400 : ℝ) (29 / 25) ∧ f r6 = 0 :=
  Classical.choose_spec (ivt_neg (show (463 / 400 : ℝ) < 29 / 25 by norm_num) hcont hs12 hs13)

theorem c01 : r0 < r1 :=
  lt_trans (b0.1).2 (lt_of_le_of_lt (by norm_num : (153 / 200 : ℝ) ≤ 177 / 200) (b1.1).1)
theorem c12 : r1 < r2 :=
  lt_trans (b1.1).2 (lt_of_le_of_lt (by norm_num : (71 / 80 : ℝ) ≤ 15 / 16) (b2.1).1)
theorem c23 : r2 < r3 :=
  lt_trans (b2.1).2 (lt_of_le_of_lt (by norm_num : (47 / 50 : ℝ) ≤ 201 / 200) (b3.1).1)
theorem c34 : r3 < r4 :=
  lt_trans (b3.1).2 (lt_of_le_of_lt (by norm_num : (403 / 400 : ℝ) ≤ 227 / 200) (b4.1).1)
theorem c45 : r4 < r5 :=
  lt_trans (b4.1).2 (lt_of_le_of_lt (by norm_num : (91 / 80 : ℝ) ≤ 461 / 400) (b5.1).1)
theorem c56 : r5 < r6 :=
  lt_trans (b5.1).2 (lt_of_le_of_lt (by norm_num : (231 / 200 : ℝ) ≤ 463 / 400) (b6.1).1)

theorem pos0 : 0 < r0 := lt_trans (by norm_num : (0 : ℝ) < 61 / 80) (b0.1).1
theorem pos1 : 0 < r1 := lt_trans (by norm_num : (0 : ℝ) < 177 / 200) (b1.1).1
theorem pos2 : 0 < r2 := lt_trans (by norm_num : (0 : ℝ) < 15 / 16) (b2.1).1
theorem pos3 : 0 < r3 := lt_trans (by norm_num : (0 : ℝ) < 201 / 200) (b3.1).1
theorem pos4 : 0 < r4 := lt_trans (by norm_num : (0 : ℝ) < 227 / 200) (b4.1).1
theorem pos5 : 0 < r5 := lt_trans (by norm_num : (0 : ℝ) < 461 / 400) (b5.1).1
theorem pos6 : 0 < r6 := lt_trans (by norm_num : (0 : ℝ) < 463 / 400) (b6.1).1

theorem t02 : r0 < r2 := lt_trans c01 c12
theorem t03 : r0 < r3 := lt_trans t02 c23
theorem t04 : r0 < r4 := lt_trans t03 c34
theorem t05 : r0 < r5 := lt_trans t04 c45
theorem t06 : r0 < r6 := lt_trans t05 c56
theorem t13 : r1 < r3 := lt_trans c12 c23
theorem t14 : r1 < r4 := lt_trans t13 c34
theorem t15 : r1 < r5 := lt_trans t14 c45
theorem t16 : r1 < r6 := lt_trans t15 c56
theorem t24 : r2 < r4 := lt_trans c23 c34
theorem t25 : r2 < r5 := lt_trans t24 c45
theorem t26 : r2 < r6 := lt_trans t25 c56
theorem t35 : r3 < r5 := lt_trans c34 c45
theorem t36 : r3 < r6 := lt_trans t35 c56
theorem t46 : r4 < r6 := lt_trans c45 c56

theorem nm1 : ¬ r1 ∈ ({r0} : Finset ℝ) := by
  intro h; rw [Finset.mem_singleton] at h; linarith [c01, h]
theorem nm2 : ¬ r2 ∈ insert r1 ({r0} : Finset ℝ) := by
  intro h; rw [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · linarith [c12, h]
  · linarith [t02, h]
theorem nm3 : ¬ r3 ∈ insert r2 (insert r1 ({r0} : Finset ℝ)) := by
  intro h; rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h
  · linarith [c23, h]
  · linarith [t13, h]
  · linarith [t03, h]
theorem nm4 : ¬ r4 ∈ insert r3 (insert r2 (insert r1 ({r0} : Finset ℝ))) := by
  intro h
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h
  · linarith [c34, h]
  · linarith [t24, h]
  · linarith [t14, h]
  · linarith [t04, h]
theorem nm5 : ¬ r5 ∈ insert r4 (insert r3 (insert r2 (insert r1 ({r0} : Finset ℝ)))) := by
  intro h
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton] at h
  rcases h with h | h | h | h | h
  · linarith [c45, h]
  · linarith [t35, h]
  · linarith [t25, h]
  · linarith [t15, h]
  · linarith [t05, h]
theorem nm6 : ¬ r6 ∈
    insert r5 (insert r4 (insert r3 (insert r2 (insert r1 ({r0} : Finset ℝ))))) := by
  intro h
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h
  · linarith [c56, h]
  · linarith [t46, h]
  · linarith [t36, h]
  · linarith [t26, h]
  · linarith [t16, h]
  · linarith [t06, h]

def S : Finset ℝ :=
  insert r6 (insert r5 (insert r4 (insert r3 (insert r2 (insert r1 {r0})))))

theorem hcard : S.card = 7 := by
  change (insert r6 (insert r5 (insert r4 (insert r3 (insert r2 (insert r1
    ({r0} : Finset ℝ))))))).card = 7
  rw [Finset.card_insert_of_notMem nm6, Finset.card_insert_of_notMem nm5,
    Finset.card_insert_of_notMem nm4, Finset.card_insert_of_notMem nm3,
    Finset.card_insert_of_notMem nm2, Finset.card_insert_of_notMem nm1, Finset.card_singleton]

theorem hmem : ∀ x ∈ S, 0 < x ∧ f x = 0 := by
  intro x hx
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h | h | h | h | h
  · subst h; exact ⟨pos6, b6.2⟩
  · subst h; exact ⟨pos5, b5.2⟩
  · subst h; exact ⟨pos4, b4.2⟩
  · subst h; exact ⟨pos3, b3.2⟩
  · subst h; exact ⟨pos2, b2.2⟩
  · subst h; exact ⟨pos1, b1.2⟩
  · subst h; exact ⟨pos0, b0.2⟩

end

end PEqualNP.Outside.L_gct_141

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_gct_141 : (∃ S : Finset ℝ, 7 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13) = 0) := by
  exact ⟨PEqualNP.Outside.L_gct_141.S, by
    rw [PEqualNP.Outside.L_gct_141.hcard], PEqualNP.Outside.L_gct_141.hmem⟩
