import FormalConjectures.ErdosProblems.«13»
import Mathlib.Data.Nat.Log

-- Credit: @skytracker404

open Finset

namespace OMA.R_Erdos13_erdos_13_variants_general_R2

/-- The two-summand case proved by Bedert, arXiv:2301.07065. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    Erdos13.IsForbiddenTripleFree A → (A.card : ℝ) ≤ (N : ℝ) / 3 + C

/-- The remaining case has at least three summands, includes its upper endpoint,
and has more than a fixed number of elements below the range handled by the injection. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ K : ℕ, ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N, N ∈ A →
    (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) →
      ¬ (a ∣ ∑ i, b i)) →
    K < (A.filter fun a => (r + 1) * a ≤ (r - 1) * N + r * N / (r + 1)).card →
    (A.card : ℝ) ≤ (N : ℝ) / (r + 1) + C

/-- Scaling an integer by its largest power of two that fits in the interval
places it above the midpoint. -/
lemma power_two_top {N a : ℕ} (ha : 0 < a) (haN : a ≤ N) :
    a * 2 ^ (Nat.log 2 (N / a)) ∈ Ioc (N / 2) N := by
  have hdiv : 0 < N / a := Nat.div_pos haN ha
  have hpow := Nat.pow_log_le_self 2 hdiv.ne'
  have hle := (Nat.le_div_iff_mul_le ha).mp hpow
  have hlt := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (N / a))
  apply mem_Ioc.mpr
  refine ⟨?_, by simpa [Nat.mul_comm] using hle⟩
  have htwice : N < (a * 2 ^ (Nat.log 2 (N / a))) * 2 := by
    simpa [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hlt
  omega

lemma primitive_bound {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hfree : ∀ a ∈ A, ∀ b ∈ A, a < b → ¬a ∣ b) :
    (A.card : ℝ) ≤ (N : ℝ) / 2 + 1 := by
  let k (a : ℕ) := Nat.log 2 (N / a)
  let f (a : ℕ) := a * 2 ^ k a
  have hpos {a : ℕ} (ha : a ∈ A) : 0 < a := (mem_Icc.mp (hA ha)).1
  have hdvd (a b : ℕ) (h : f a = f b) (hk : k b ≤ k a) : a ∣ b := by
    obtain ⟨d, hd⟩ := pow_dvd_pow (2 : ℕ) hk
    refine ⟨d, ?_⟩
    have hc : (a * d) * 2 ^ k b = b * 2 ^ k b := by
      calc
        (a * d) * 2 ^ k b = a * (2 ^ k b * d) := by ac_rfl
        _ = f a := by rw [← hd]
        _ = b * 2 ^ k b := h
    exact (Nat.eq_of_mul_eq_mul_right (pow_pos (by decide) _) hc).symm
  have hdvd_eq {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (h : a ∣ b) : a = b := by
    have hab := Nat.le_of_dvd (hpos hb) h
    exact le_antisymm hab (le_of_not_gt fun hlt => hfree a ha b hb hlt h)
  have hcard : A.card ≤ (Ioc (N / 2) N).card := by
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      exact power_two_top (hpos ha) (mem_Icc.mp (hA ha)).2
    · intro a ha b hb heq
      rcases le_total (k a) (k b) with hab | hba
      · exact (hdvd_eq hb ha (hdvd b a heq.symm hab)).symm
      · exact hdvd_eq ha hb (hdvd a b heq hba)
  rw [Nat.card_Ioc] at hcard
  have htwice : 2 * A.card ≤ N + 1 := by omega
  have hreal : 2 * (A.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast htwice
  linarith

lemma one_term_and_copies (r b N : ℕ) (hr : 0 < r) :
    ∃ f : Fin r → ℕ, (∀ i, f i = b ∨ f i = N) ∧ (∑ i, f i) = b + (r - 1) * N := by
  cases r with
  | zero => omega
  | succ k =>
    refine ⟨Fin.cons b (fun _ : Fin k => N), ?_, ?_⟩
    · exact Fin.cases (by simp) (fun _ => by simp)
    · simp [Fin.sum_univ_succ]

/-- Each element in the intermediate range occupies a distinct missing slot in
the top interval. The same interval also contains every element above the threshold. -/
lemma bound_with_low_elements {r N : ℕ} {A : Finset ℕ} (hr : 0 < r)
    (hA : A ⊆ Icc 1 N) (hN : N ∈ A)
    (hfree : ∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) →
      ¬ (a ∣ ∑ i, b i)) :
    (A.card : ℝ) ≤ (N : ℝ) / (r + 1) +
      (A.filter fun a => (r + 1) * a ≤ (r - 1) * N + r * N / (r + 1)).card + 1 := by
  classical
  let T := r * N / (r + 1)
  let base := (r - 1) * N
  let low := A.filter fun a => (r + 1) * a ≤ base + T
  let remaining := A.filter fun a => ¬(r + 1) * a ≤ base + T
  let slot (a : ℕ) := (r + 1) * a - base
  let f (a : ℕ) := if T < a then a else slot a
  have hT : (r + 1) * T ≤ r * N := by
    simpa [T, Nat.mul_comm] using Nat.div_mul_le_self (r * N) (r + 1)
  have hbase : base + N = r * N := by
    change (r - 1) * N + N = r * N
    calc
      (r - 1) * N + N = (r - 1 + 1) * N := by rw [Nat.add_mul, Nat.one_mul]
      _ = r * N := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have hslot {a : ℕ} (ha : a ∈ remaining) (hat : a ≤ T) :
      T < slot a ∧ slot a ≤ N ∧ slot a + base = (r + 1) * a := by
    have hlo : base + T < (r + 1) * a := lt_of_not_ge (mem_filter.mp ha).2
    have hhi := (Nat.mul_le_mul_left (r + 1) hat).trans hT
    dsimp [slot]
    omega
  have hhole {a : ℕ} (ha : a ∈ remaining) (hat : a ≤ T) : slot a ∉ A := by
    intro hm
    obtain ⟨hlo, hhi, hsum⟩ := hslot ha hat
    obtain ⟨b, hb, hs⟩ := one_term_and_copies r (slot a) N hr
    apply hfree a (mem_filter.mp ha).1 b
    · intro i
      rcases hb i with h | h <;> simp [h, hm, hN]
    · intro i
      rcases hb i with h | h <;> omega
    · rw [hs]
      change a ∣ slot a + base
      rw [hsum, Nat.mul_comm]
      exact dvd_mul_right _ _
  have htop : remaining.card ≤ (Ioc T N).card := by
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      by_cases h : T < a
      · exact mem_Ioc.mpr ⟨by simp [f, h], by simpa [f, h] using (mem_Icc.mp (hA (mem_filter.mp ha).1)).2⟩
      · obtain ⟨hlo, hhi, _⟩ := hslot ha (le_of_not_gt h)
        simpa [f, h, mem_Ioc] using And.intro hlo hhi
    · intro a ha b hb heq
      by_cases hta : T < a <;> by_cases htb : T < b
      · simpa [f, hta, htb] using heq
      · have h := hhole hb (le_of_not_gt htb)
        have he : a = slot b := by simpa [f, hta, htb] using heq
        exact (h (he ▸ (mem_filter.mp ha).1)).elim
      · have h := hhole ha (le_of_not_gt hta)
        have he : slot a = b := by simpa [f, hta, htb] using heq
        exact (h (he.symm ▸ (mem_filter.mp hb).1)).elim
      · have he : slot a = slot b := by simpa [f, hta, htb] using heq
        have ea := (hslot ha (le_of_not_gt hta)).2.2
        have eb := (hslot hb (le_of_not_gt htb)).2.2
        rw [he, eb] at ea
        exact Nat.eq_of_mul_eq_mul_left (by omega) ea.symm
  rw [Nat.card_Ioc] at htop
  have hpartition : low.card + remaining.card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) (fun a => (r + 1) * a ≤ base + T)
  have hcard : A.card ≤ N - T + low.card := by omega
  have hTN : T ≤ N := by
    have h : (r + 1) * T ≤ (r + 1) * N := hT.trans (by nlinarith)
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have hdecomp : r * N % (r + 1) + (r + 1) * T = r * N := Nat.mod_add_div _ _
  have hrem : r * N % (r + 1) < r + 1 := Nat.mod_lt _ (by omega)
  have hTreal : (T : ℝ) ≤ N := by exact_mod_cast hTN
  have hdecompR : (r * N % (r + 1) : ℕ) + ((r : ℝ) + 1) * (T : ℝ) =
      (r : ℝ) * (N : ℝ) := by exact_mod_cast hdecomp
  have hremR : ((r * N % (r + 1) : ℕ) : ℝ) < (r : ℝ) + 1 := by exact_mod_cast hrem
  have hrR : 0 < (r : ℝ) + 1 := by positivity
  have hinterval : (N : ℝ) - T ≤ (N : ℝ) / (r + 1) + 1 := by
    have hquot : (N : ℝ) - T - 1 ≤ (N : ℝ) / (r + 1) := by
      apply (le_div_iff₀ hrR).mpr
      linarith
    linarith
  have hcardR : (A.card : ℝ) ≤ (N : ℝ) - T + (low.card : ℝ) := by
    exact_mod_cast hcard
  dsimp [low, base, T] at *
  linarith

theorem main : H1 → H2 → type_of% @Erdos13.erdos_13.variants.general := by
  intro htwo hlarge r
  by_cases hr0 : r = 0
  · subst r
    refine ⟨0, fun N A hA _ => ?_⟩
    have hcard := Finset.card_le_card hA
    rw [Nat.card_Icc] at hcard
    norm_num
    exact_mod_cast hcard
  by_cases hr1 : r = 1
  · subst r
    refine ⟨1, fun N A hA hfree => ?_⟩
    norm_num
    apply primitive_bound hA
    intro a ha b hb hab
    simpa [Fin.sum_univ_one] using
      hfree a ha (fun _ : Fin 1 => b) (fun _ => hb) (fun _ => hab)
  by_cases hr2 : r = 2
  · subst r
    obtain ⟨C, hC⟩ := htwo
    refine ⟨C, fun N A hA hfree => ?_⟩
    norm_num
    apply hC N A hA
    intro a ha b hb c hc habc
    let f : Fin 2 → ℕ := Fin.cons b (fun _ : Fin 1 => c)
    have hfmem : ∀ i : Fin 2, f i ∈ A := by
      intro i
      refine Fin.cases (motive := fun i => f i ∈ A) ?_ (fun _ => ?_) i
      · simpa [f] using hb
      · simpa [f] using hc
    have hflt : ∀ i : Fin 2, a < f i := by
      intro i
      refine Fin.cases (motive := fun i => a < f i) ?_ (fun _ => ?_) i
      · simpa [f] using lt_of_lt_of_le habc (min_le_left b c)
      · simpa [f] using lt_of_lt_of_le habc (min_le_right b c)
    simpa [Fin.sum_univ_two, f] using hfree a ha f hfmem hflt
  obtain ⟨K, C, hC⟩ := hlarge r (by omega)
  refine ⟨max C 0 + K + 1, fun N A hA hfree => ?_⟩
  have hnonneg : 0 ≤ max C 0 := le_max_right _ _
  by_cases hne : A.Nonempty
  · let M := A.max' hne
    have hM : M ∈ A := A.max'_mem hne
    have hMN : M ≤ N := (mem_Icc.mp (hA hM)).2
    have hAM : A ⊆ Icc 1 M := fun a ha => mem_Icc.mpr ⟨(mem_Icc.mp (hA ha)).1, A.le_max' a ha⟩
    have hmono : (M : ℝ) / (r + 1) ≤ (N : ℝ) / (r + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hMN) (by positivity)
    let count := (A.filter fun a => (r + 1) * a ≤ (r - 1) * M + r * M / (r + 1)).card
    by_cases hK : K < count
    · have hupper := hC M A hAM hM hfree hK
      have hCmax : C ≤ max C 0 := le_max_left _ _
      linarith [show 0 ≤ (K : ℝ) by positivity]
    · have hcount : (count : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_of_not_gt hK
      have hupper := bound_with_low_elements (show 0 < r by omega) hAM hM hfree
      change (A.card : ℝ) ≤ (M : ℝ) / (r + 1) + (count : ℝ) + 1 at hupper
      linarith
  · have hzero := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hzero, Finset.card_empty, Nat.cast_zero]
    positivity

end OMA.R_Erdos13_erdos_13_variants_general_R2
