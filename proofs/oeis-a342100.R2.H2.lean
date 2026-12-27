import OMAReductions.R_oeis_a342100_R2

-- Step oeis-a342100.R2.H2
-- Credit: @YaYaYaYaDenia
/-
# A strict density bound for R2.H2 of OEIS A342100

The computation starts with the count at 8193. It bounds every
prefix from 8193 through 200705 by scanning 47 blocks of length 4096.
The running excess is computed with weights 100000 and 24949.
Nine consecutive bounded certificates take over through 10^7. In particular
the outer endpoints of the tree calculation are 200705 and 10000000.
The bound 24949/100000 is strictly below the density at 7254.

R1 already resolved the original problem. This standalone calculation
specializes the prime-valuation trees and finite sieve of vavo's #297771.
The compressed tables and the bounds obtained from them are all checked
by Lean. The tree argument counts integers by exact small prime exponents
and bounds the remaining cofactors by a sieve and moment inequalities.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9d934a16f02b2b3b383a2f7cf30911973b048cdb/proofs/oeis-a342100.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/297771
-- Credit: @vavo
-- Prefix and tail bounds from https://github.com/lefttosolve2/open-math-agents/pull/295265
-- Adapted from https://github.com/lefttosolve2/open-math-agents/pull/276157
-- Credit: @MMexicann

namespace OMA.A342100

def Rough (p m : ℕ) : Prop := ∀ q ∈ m.primeFactors, p ≤ q

instance roughDec (p : ℕ) : DecidablePred (Rough p) := by
  intro m
  unfold Rough
  infer_instance

def eligible (p : ℕ) (δ : ℚ) (m : ℕ) : Prop :=
  Rough p m ∧ δ ≤ ∑ q ∈ m.primeFactors, (1:ℚ)/q

instance eligibleDec (p : ℕ) (δ : ℚ) : DecidablePred (eligible p δ) := by
  intro m
  unfold eligible
  infer_instance

/-- Removing one prime factor costs at most its reciprocal. If the
factor occurs more than once, it is still counted after division. -/
theorem eligible_div {p q m : ℕ} {δ : ℚ} (hp : 2 ≤ p)
    (hel : eligible p δ m) (hq : q ∈ m.primeFactors) :
    1 ≤ m / q ∧ eligible p (δ - 1/(p:ℚ)) (m / q) := by
  obtain ⟨pq, hdiv, hm⟩ := Nat.mem_primeFactors.mp hq
  have heq : q * (m / q) = m := Nat.mul_div_cancel' hdiv
  have hn : m / q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at heq
    exact hm heq.symm
  have he : m.primeFactors.erase q ⊆ (m / q).primeFactors := by
    intro r hr
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hr
    refine Nat.mem_primeFactors.mpr ⟨pr, ?_, hn⟩
    rw [← heq] at hd
    exact (pr.dvd_mul.mp hd).resolve_left (fun h => hne ((Nat.prime_dvd_prime_iff_eq pr pq).mp h))
  have hnon := Nat.primeFactors_mono (show m / q ∣ m from ⟨q,by rw [mul_comm, heq]⟩) hm
  refine ⟨Nat.one_le_iff_ne_zero.mpr hn, fun r hr => hel.1 r (hnon hr), ?_⟩
  have hsum : (∑ r ∈ m.primeFactors.erase q, (1:ℚ)/r) ≤
      ∑ r ∈ (m/q).primeFactors, (1:ℚ)/r :=
    Finset.sum_le_sum_of_subset_of_nonneg he (fun r _ _ => by positivity)
  have hc : (1:ℚ)/q ≤ 1/(p:ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hel.1 q hq)
  have hh := hel.2
  rw [← Finset.add_sum_erase _ _ hq] at hh
  linarith

private theorem threshold_shift {k p : ℕ} {δ : ℚ}
    (hδ : ∀ j < k + 1, (j:ℚ)/p < δ) :
    ∀ j < k, (j:ℚ)/p < δ - 1/(p:ℚ) := by
  intro j hj
  have h := hδ (j+1) (by omega)
  rw [Nat.cast_add, Nat.cast_one, add_div] at h
  exact lt_sub_iff_add_lt.mpr h

theorem vanish (p m k : ℕ) (δ : ℚ) (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hel : eligible p δ m) (hδ : ∀ j < k, (j:ℚ)/p < δ) : p^k ≤ m := by
  induction k generalizing m δ with
  | zero => simpa using hm
  | succ k ih =>
    have hpos : 0 < δ := by simpa using hδ 0 (by omega)
    have hne : m.primeFactors.Nonempty := by
      by_contra hb
      have hh := hel.2
      rw [Finset.not_nonempty_iff_eq_empty.mp hb, Finset.sum_empty] at hh
      exact (not_le_of_gt hpos) hh
    obtain ⟨q,hq⟩ := hne
    obtain ⟨hmq, he⟩ := eligible_div hp hel hq
    rw [pow_succ]
    exact (Nat.mul_le_mul (ih (m/q) _ hmq he (threshold_shift hδ))
      (hel.1 q hq)).trans (Nat.div_mul_le_self m q)


private def counted (p x : ℕ) (δ : ℚ) : Finset ℕ :=
  (Finset.Icc 1 x).filter (eligible p δ)

private theorem div_inject (p x q : ℕ) (δ : ℚ) (hp : 2 ≤ p) :
    ((counted p x δ).filter (fun m => q ∈ m.primeFactors)).card ≤
      (counted p (x / q) (δ - 1/(p:ℚ))).card := by
  apply Finset.card_le_card_of_injOn (fun m => m/q)
  · intro m hm
    obtain ⟨hc,hq⟩ := Finset.mem_filter.mp hm
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hc
    obtain ⟨hmq,he'⟩ := eligible_div hp he hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hmq,Nat.div_le_div_right (Finset.mem_Icc.mp hx).2⟩,he'⟩
  · intro m hm n hn h
    have a := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hm).2).2.1
    have b := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hn).2).2.1
    change m/q = n/q at h
    exact (Nat.mul_div_cancel' a).symm.trans ((congrArg (q * ·) h).trans (Nat.mul_div_cancel' b))

private theorem first_moment (p x : ℕ) (δ : ℚ) (hp : 2 ≤ p) :
    ((counted p x δ).card:ℚ) * δ ≤
      ∑ q ∈ (Finset.Icc p x).filter Nat.Prime,
        ((counted p (x / q) (δ - 1/(p:ℚ))).card:ℚ) * (1/(q:ℚ)) := by
  let S := (Finset.Icc p x).filter Nat.Prime
  let T := counted p x δ
  calc
    (T.card:ℚ) * δ = ∑ _ ∈ T, δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ T, ∑ q ∈ S, if q ∈ m.primeFactors then (1:ℚ) / q else 0 := by
      refine Finset.sum_le_sum ?_
      intro m hm
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1,hmx⟩ := Finset.mem_Icc.mp hx
      rw [← Finset.sum_filter]
      refine he.2.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      intro q hq
      obtain ⟨pq,hqm,_⟩ := Nat.mem_primeFactors.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨he.1 q hq,(Nat.le_of_dvd hm1 hqm).trans hmx⟩,pq⟩,hq⟩
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum ?_
      intro q _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast div_inject p x q δ hp) (by positivity)


private theorem moment_core (p x k : ℕ) (δ M r : ℚ) (hp : 2 ≤ p)
    (hM : (∑ q ∈ (Finset.Icc p x).filter Nat.Prime, (1:ℚ)/q^2) ≤ M)
    (hδ : ∀ j < k, (j:ℚ)/p < δ) (hr : 0 ≤ r)
    (hbase : ∀ y : ℕ, ((counted p y (δ - (k:ℚ)/p)).card:ℚ) ≤ y*r) :
    ((counted p x δ).card:ℚ) * ∏ j ∈ Finset.range k, (δ - (j:ℚ)/p) ≤ x*M^k*r := by
  induction k generalizing x δ with
  | zero => simpa using hbase x
  | succ k ih =>
    have hM0 : 0 ≤ M := le_trans
      (Finset.sum_nonneg (fun _ _ => by positivity)) hM
    let W := ∏ j ∈ Finset.range k, (δ - 1/(p:ℚ) - (j:ℚ)/p)
    have hW : 0 ≤ W := Finset.prod_nonneg (fun j hj =>
      (sub_pos.mpr (threshold_shift hδ j (Finset.mem_range.mp hj))).le)
    have hprod : (∏ j ∈ Finset.range (k+1), (δ - (j:ℚ)/p)) = δ * W := by
      rw [Finset.prod_range_succ', mul_comm δ]
      simp only [Nat.cast_zero,zero_div,sub_zero]
      refine congrArg (· * δ) (Finset.prod_congr rfl ?_)
      intro j _
      rw [Nat.cast_add,Nat.cast_one,add_div]
      ring
    let S := (Finset.Icc p x).filter Nat.Prime
    rw [hprod, ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right (first_moment p x δ hp) hW) ?_
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ q ∈ S, (x:ℚ)*M^k*r * (1/(q:ℚ)^2) := by
        refine Finset.sum_le_sum ?_
        intro q hq
        have hq0 : 0 < (q:ℚ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.pos
        have hm : (∑ t ∈ (Finset.Icc p (x / q)).filter Nat.Prime, (1:ℚ)/t^2) ≤ M := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hM
          intro t ht
          obtain ⟨hb,htp⟩ := Finset.mem_filter.mp ht
          obtain ⟨ht1,ht2⟩ := Finset.mem_Icc.mp hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨ht1,ht2.trans (Nat.div_le_self x q)⟩,htp⟩
        have hi := ih (x / q) (δ - 1/(p:ℚ)) hm (threshold_shift hδ) (by
          intro y
          rw [show δ - 1/(p:ℚ) - (k:ℚ)/p = δ - ((k+1:ℕ):ℚ)/p by
            rw [Nat.cast_add, Nat.cast_one, add_div]
            ring]
          exact hbase y)
        have hquot : ((x/q:ℕ):ℚ) ≤ (x:ℚ)/q :=
          (le_div_iff₀ hq0).mpr (by exact_mod_cast Nat.div_mul_le_self x q)
        rw [mul_right_comm _ _ W]
        apply le_trans (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 1/(q:ℚ)))
        apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hquot (pow_nonneg hM0 k)) hr) (by positivity : 0 ≤ 1/(q:ℚ)))
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [← Finset.mul_sum, pow_succ]
        exact (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ (x:ℚ)*M^k*r)).trans (le_of_eq (by ring))

theorem moment (p x k : ℕ) (δ M : ℚ) (hp : 2 ≤ p)
    (hM : (∑ q ∈ (Finset.Icc p x).filter Nat.Prime, (1:ℚ)/q^2) ≤ M)
    (hδ : ∀ j < k, (j:ℚ)/p < δ) :
    (((Finset.Icc 1 x).filter (eligible p δ)).card:ℚ) *
      ∏ j ∈ Finset.range k, (δ - (j:ℚ)/p) ≤ x*M^k := by
  rw [← mul_one ((x:ℚ)*M^k)]
  refine moment_core p x k δ M 1 hp hM hδ zero_le_one ?_
  intro y
  rw [mul_one]
  have h := Finset.card_filter_le (s := Finset.Icc 1 y) (eligible p (δ - (k:ℚ)/p))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact_mod_cast h

theorem moment_rough (p x k : ℕ) (δ M r : ℚ) (hp : 2 ≤ p)
    (hM : (∑ q ∈ (Finset.Icc p x).filter Nat.Prime, (1:ℚ)/q^2) ≤ M)
    (hδ : ∀ j ≤ k, (j:ℚ)/p < δ) (hr : 0 ≤ r)
    (hrough : ∀ y : ℕ, p ≤ y → (((Finset.Icc 1 y).filter (Rough p)).card:ℚ) ≤ y*r) :
    (((Finset.Icc 1 x).filter (eligible p δ)).card:ℚ) *
      ∏ j ∈ Finset.range k, (δ - (j:ℚ)/p) ≤ x*M^k*r := by
  refine moment_core p x k δ M r hp hM (fun j hj => hδ j hj.le) hr ?_
  intro y
  by_cases hy : p ≤ y
  · refine le_trans ?_ (hrough y hy)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hx,he.1⟩
  · have hzero : counted p y (δ - (k:ℚ)/p) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1,hmy⟩ := Finset.mem_Icc.mp hx
      have h := vanish p m 1 _ hp hm1 he (by
        intro j hj
        have : j = 0 := by omega
        simpa [this] using sub_pos.mpr (hδ k le_rfl))
      rw [pow_one] at h
      exact hy (h.trans hmy)
    rw [hzero,Finset.card_empty,Nat.cast_zero]
    positivity

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def Count (p a b x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun m => Rough p m ∧ b*m ≤ a*(σ 1 m))).card

def PowCount (p a b i x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun m => Rough p m ∧ b*p^i*m ≤ a*(σ 1 (p^i*m)))).card

theorem count_eq (p a b x : ℕ) : Count p a b x = PowCount p a b 0 x := by
  simp [Count, PowCount]

theorem count_rec (p a b i x q : ℕ) (hp : p.Prime) (_hq : p < q)
    (hgap : ∀ r : ℕ, p < r → r < q → ¬ r.Prime) :
    PowCount p a b i x ≤ Count q (a*(σ 1 (p^i))) (b*p^i) x + PowCount p a b (i+1) (x/p) := by
  let S := (Finset.Icc 1 x).filter (fun m => Rough p m ∧ b*p^i*m ≤ a*(σ 1 (p^i*m)))
  change S.card ≤ _
  rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun m => p ∣ m), add_comm]
  apply Nat.add_le_add
  · apply Finset.card_le_card
    intro m hm
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hm
    obtain ⟨hx,hr,hσ⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨hx,?_,?_⟩
    · intro t ht
      obtain ⟨pt,hd,_⟩ := Nat.mem_primeFactors.mp ht
      have hne : p ≠ t := fun h => hn (h.symm ▸ hd)
      exact le_of_not_gt (fun h => hgap t (lt_of_le_of_ne (hr t ht) hne) h pt)
    · rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hn).symm,
          ← mul_assoc] at hσ
      exact hσ
  · apply Finset.card_le_card_of_injOn (fun m => m / p)
    · intro m hm
      obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hm
      obtain ⟨hx,hr,hσ⟩ := Finset.mem_filter.mp hs
      obtain ⟨hm1,hmx⟩ := Finset.mem_Icc.mp hx
      have he : p * (m / p) = m := Nat.mul_div_cancel' hd
      have hpos : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd hm1 hd) hp.pos
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hpos,Nat.div_le_div_right hmx⟩, ?_, ?_⟩
      · intro t ht
        exact hr t (Nat.primeFactors_mono (show m/p ∣ m from ⟨p,by rw [mul_comm, he]⟩)
          (by omega) ht)
      · rw [pow_succ, ← mul_assoc b, mul_assoc (b * p^i), he, mul_assoc (p^i), he]
        exact hσ
    · intro m hm n hn h
      have a := (Finset.mem_filter.mp hm).2
      have b := (Finset.mem_filter.mp hn).2
      change m / p = n / p at h
      exact (Nat.mul_div_cancel' a).symm.trans ((congrArg (p * ·) h).trans (Nat.mul_div_cancel' b))

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => p * geom p i + 1

private theorem geom_eq (p i : ℕ) : geom p i = ∑ j ∈ Finset.range (i+1), p^j := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, ih, Finset.sum_range_succ' (fun j => p^j) (i+1), Finset.mul_sum]
    simp only [pow_succ', pow_zero]

theorem sigma_pow (p i : ℕ) (hp : p.Prime) : σ 1 (p^i) = geom p i := by
  rw [geom_eq, sigma_one_apply_prime_pow hp]

private theorem sigma_limit {p m : ℕ} (i : ℕ) (hp : p.Prime) (hm : m ≠ 0) :
    σ 1 (p^i*m) * (p-1) ≤ p^i*p*σ 1 m := by
  obtain ⟨e,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have he : p^e ≤ σ 1 (p^e) := by
    rw [sigma_pow p e hp, geom_eq]
    exact Finset.single_le_sum (f := fun j => p^j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self e))
  rw [← mul_assoc, ← pow_add,
      isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hn).symm,
      isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hn).symm,
      mul_right_comm, ← mul_assoc, sigma_pow p (i+e) hp, geom_eq,
      geom_sum_mul_of_one_le hp.pos, pow_succ, pow_add, mul_right_comm (p^i)]
  exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ he))

theorem count_lim (p a b i x : ℕ) (hp : p.Prime) :
    PowCount p a b i x ≤ Count p (a*p) (b*(p-1)) x := by
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hx,hr,hσ⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_filter.mpr ⟨hx,hr,?_⟩
  have hm0 : m ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hx).1
  apply le_of_mul_le_mul_left _ (pow_pos hp.pos i)
  calc
    p^i*(b*(p-1)*m) = b*p^i*m*(p-1) := by ring
    _ ≤ a*σ 1 (p^i*m)*(p-1) := Nat.mul_le_mul_right _ hσ
    _ = a*(σ 1 (p^i*m)*(p-1)) := by rw [mul_assoc]
    _ ≤ a*(p^i*p*σ 1 m) := Nat.mul_le_mul_left _ (sigma_limit i hp hm0)
    _ = p^i*(a*p*σ 1 m) := by ring

end OMA.A342100

namespace OMA.A342100

open Finset

/-- An integer upper sum. Beyond 256 the factorial gives a single gcd test. -/
private def pCost (n : ℕ) : ℕ :=
  if (if n ≤ 256 then n == Nat.minFac n else Nat.gcd n (Nat.factorial 256) == 1) then
    1000000000000000 / (n*n) + 1
  else 0

private def pScan : ℕ → ℕ → ℕ
  | 0, n => pCost n
  | k+1, n => pScan k n + pScan k (n + 2^k)

set_option maxHeartbeats 6000000 in
private theorem pScan_check : pScan 16 2 ≤ 452246200000000 := by decide +kernel

private theorem pScan_eq (k n : ℕ) :
    pScan k n = ∑ q ∈ Ico n (n + 2^k), pCost q := by
  induction k generalizing n with
  | zero => simp [pScan]
  | succ k ih =>
    rw [pScan, ih, ih, sum_Ico_consecutive pCost (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
    rw [pow_succ]
    congr 2
    omega

private theorem prime_cost {q : ℕ} (h : q.Prime) :
    (1:ℚ) / q^2 ≤ (pCost q : ℚ) / 1000000000000000 := by
  have he : pCost q = 1000000000000000 / (q*q) + 1 := by
    by_cases hq : q ≤ 256
    · simp [pCost, hq, h.minFac_eq]
    · have h' : Nat.gcd q (Nat.factorial 256) = 1 :=
        h.coprime_factorial_of_lt (by omega)
      simp [pCost, hq, h']
  have ht := Nat.div_add_mod 1000000000000000 (q*q)
  have hl := Nat.mod_lt 1000000000000000 (Nat.mul_pos h.pos h.pos)
  have hs : 1000000000000000 ≤ pCost q * q^2 := by
    rw [he, pow_two, add_mul, one_mul, mul_comm (_ / _)]
    omega
  have hp : (0 : ℚ) < q := by exact_mod_cast h.pos
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  rw [one_mul]
  exact_mod_cast hs

private theorem prime_segment :
    (∑ q ∈ (Ico 2 65538).filter Nat.Prime, (1:ℚ)/q^2) ≤ 4522462/10000000 := by
  have H := pScan_check
  rw [pScan_eq] at H
  change (∑ q ∈ Ico 2 65538, pCost q) ≤ 452246200000000 at H
  calc
    _ ≤ ∑ q ∈ (Ico 2 65538).filter Nat.Prime, (pCost q : ℚ)/1000000000000000 :=
      sum_le_sum fun _ h => prime_cost (mem_filter.mp h).2
    _ ≤ ∑ q ∈ Ico 2 65538, (pCost q : ℚ)/1000000000000000 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = ((∑ q ∈ Ico 2 65538, pCost q : ℕ) : ℚ) / 1000000000000000 := by
      simp only [Nat.cast_sum, div_eq_mul_inv, sum_mul]
    _ ≤ (452246200000000:ℚ) / 1000000000000000 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast H
    _ = _ := by norm_num

/-- At most 48 reduced residue classes modulo 210 can occur. -/
private theorem prime_window (a : ℕ) (ha : 210 < a) :
    ((Ico a (a+210)).filter Nat.Prime).card ≤ 48 := by
  have hcard : ((range 210).filter (fun j => j.Coprime 210)).card = 48 := by
    decide +kernel
  rw [← hcard]
  apply card_le_card_of_injOn (fun q => q % 210)
  · intro q hq
    have H := mem_filter.mp hq
    have hl := (mem_Ico.mp H.1).1
    have hc : q.Coprime 210 :=
      H.2.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd (by decide : 0 < 210) h
        omega)
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    change Nat.gcd (q % 210) 210 = 1
    rw [← Nat.gcd_rec]
    exact hc.symm
  · intro m hm n hn he
    have H := mem_Ico.mp (mem_filter.mp hm).1
    have G := mem_Ico.mp (mem_filter.mp hn).1
    change m % 210 = n % 210 at he
    omega

private theorem prime_window_bound (a : ℕ) (ha : 210 < a) :
    (∑ q ∈ (Ico a (a+210)).filter Nat.Prime, (1:ℚ)/q^2) + 48/210/(a:ℚ) ≤
      48/210/((a:ℚ)-210) := by
  have ha' : (210:ℚ) < a := by exact_mod_cast ha
  have hp : (0:ℚ) < a := by linarith
  have hsub : (0:ℚ) < (a:ℚ)-210 := by linarith
  have hi : (∑ q ∈ (Ico a (a+210)).filter Nat.Prime, (1:ℚ)/q^2) ≤ 48 * (1/(a:ℚ)^2) := by
    calc
      _ ≤ ∑ _q ∈ (Ico a (a+210)).filter Nat.Prime, (1:ℚ)/(a:ℚ)^2 := by
        apply sum_le_sum
        intro q hq
        have hle : (a:ℚ) ≤ q := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hq).1).1
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hle 2)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast prime_window a ha
  refine (add_le_add_left hi _).trans ?_
  field_simp
  nlinarith

private theorem prime_windows (k : ℕ) :
    (∑ q ∈ (Ico 2 (65538+210*k)).filter Nat.Prime, (1:ℚ)/q^2) +
      48/210/(((65538+210*k : ℕ):ℚ)-210) ≤ 45225/100000 := by
  induction k with
  | zero =>
    change (∑ q ∈ (Ico 2 65538).filter Nat.Prime, (1:ℚ)/q^2) +
      48/210/((65538:ℚ)-210) ≤ 45225/100000
    exact (add_le_add_left prime_segment _).trans (by norm_num)
  | succ k ih =>
    let a := 65538+210*k
    rw [Nat.mul_succ, ← add_assoc]
    have hsplit : (∑ q ∈ (Ico 2 (a+210)).filter Nat.Prime, (1:ℚ)/q^2) =
        (∑ q ∈ (Ico 2 a).filter Nat.Prime, (1:ℚ)/q^2) +
        (∑ q ∈ (Ico a (a+210)).filter Nat.Prime, (1:ℚ)/q^2) := by
      simp only [sum_filter]
      exact (sum_Ico_consecutive _ (by unfold a; omega) (by omega)).symm
    rw [hsplit, Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right, add_assoc]
    exact (add_le_add_right (prime_window_bound a (by unfold a; omega)) _).trans ih

theorem sqsum (x : ℕ) :
    (∑ q ∈ (Icc 2 x).filter Nat.Prime, (1:ℚ)/q^2) ≤ 45225/100000 := by
  have hsub : (Icc 2 x).filter Nat.Prime ⊆ (Ico 2 (65538 + 210*x)).filter Nat.Prime := by
    intro q hq
    simp only [mem_filter, mem_Icc, mem_Ico] at hq ⊢
    exact ⟨⟨hq.1.1, by omega⟩, hq.2⟩
  have hpos : (210:ℚ) < ((65538+210*x : ℕ):ℚ) := by
    exact_mod_cast (show 210 < 65538+210*x by omega)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  exact (le_add_of_nonneg_right (by have := sub_pos.mpr hpos; positivity)).trans (prime_windows x)

end OMA.A342100

namespace OMA.A342100

open Finset

/-- At each index p the 10-bit field contains the least prime above p, up to 997. -/
private def primeBits : ℕ := 0x3e5f97e5f97e5f97dff7fdff7fdff7fdff7fd7f5fd7f5fd7f5fd1f47d1f47d1f47cbf2fcbf2fc7f1fc7f1fc7f1fc7f1fc7f1fc7f1fc7f1fb9ee7b9ee7b9ee7b3ecfb3ecfb3ecfadeb7adeb7a9ea7a9ea7a9ea7a9ea7a1e87a1e87a1e87a1e87a1e8797e5f97e5f97e5f97e5f8fe3f8fe3f8be2f8be2f8be2f8be2f8be2f8be2f8be2f8be2f8be2f8be2f77ddf77ddf73dcf71dc771dc76ddb76ddb76ddb76ddb76ddb76ddb76ddb75fd7f5fd7f5bd6f59d6759d6755d5755d5755d5755d5755d5755d5755d5747d1f47d1f47d1f47d1f47d1f3dcf73bcef3bcef37cdf35cd735cd735cd735cd735cd72bcaf29ca729ca729ca729ca729ca729ca71dc771dc771dc771dc771dc7713c4f13c4f13c4f13c4f13c4f13c4f13c4f05c1705c1701c0701c0701c0701c06f9be6f9be6f5bd6f5bd6f5bd6efbbeefbbeefbbeefbbee7b9ee7b9ee3b8ee3b8ee3b8eddb76ddb76ddb76d7b5ed7b5ed7b5ed7b5ecfb3ecfb3ecfb3ecfb3ecfb3ec5b16c5b16c5b16c5b16bdaf6bdaf6bdaf6bdaf6bdaf6b3aceb3aceb3aceb3aceabaaeabaaeabaaea5a96a5a96a1a86a1a86a1a86a1a86a1a86a1a8695a5693a4e93a4e93a4e8da368da368da3687a1e87a1e83a0e81a0681a0681a0681a0681a06779de779de779de779de779de779de6b9ae699a6699a66599665996659965f97e5f97e5f97e599665795e5795e5795e5194651946519464b92e4b92e4b92e4b92e4b92e4190641906419063b8ee398e6398e6398e6338ce338ce338ce2d8b62d8b62d8b62d8b62d8b62388e2388e2388e1d8761d8761d8761d8761d8761d8761d8761d8761d8760b82e098260982609826098260982609825fd7f5fd7f5fd7f5f77ddf77ddf37cdf37cdf37cdf37cdeb7adeb7ade779de779de779de779ddf77ddf77ddf77ddf77ddf77ddf77dd374dd374dcf73dcd735cd735c9725c9725c9725c9725c1705c1705c1705bb6edbb6edb76ddb76ddb76ddb16c5af6bdaf6bdaf6bdaf6bdaf6bda5695a368da368da368da368da368d9966599665996659966591645916458d6358d6358d6358d6358561585615856157f5fd7f5fd7b5ed7b5ed7b5ed755d5755d5755d56f5bd6f5bd6f5bd6f5bd6759d6759d6759d61585615855d5755b56d5b56d5b56d5b56d5b56d5154551545515454b52d4b52d4b52d4b52d4b52d4b52d4b52d3d4f53d4f5394e5374dd374dd334cd334cd334cd334cd334cd334cd334cd25495254952549525495254951b46d19465194651545515455154550f43d0d4350d4350d4350741d0741d0741d014050140501404fb3ecfb3ecfb3ecfb3ecfb3ecf13c4ef3bcef3bcef3bce93a4e93a4e5394e338ce338cdf37cdf37cdf37cdf37cdf37cdf37cd334cd334cd334cd334cd334cd334cc731cc5314c5314c1304bf2fcbf2fcbf2fcbf2fcbf2fcb52d4b32ccb32ccb32ccad2b4ad2b4ad2b4a729ca729ca328ca328ca328c9d2749d2749d2749725c95254952549525495254952548b22c8922489224892248320c8320c7f1fc7f1fc7f1fc7f1fc7f1fc7f1fc7f1fc711c4711c46d1b46b1ac6b1ac6719c6519465194611846118461184611845916459164591645314c5314c4f13c4f13c4f13c491244711c4711c4310c4310c4310c3d0f43b0ec3b0ec3b0ec350d4350d4350d42f0bc2f0bc2b0ac290a4290a42509425094250941f07c1d0741d0741d0741705c1705c1304c11044110440d0340b02c0b02c0701c050140300000

/-- The 49-bit field at p stores an upper bound on the reciprocal-square sum
over primes at least p, scaled by 10^15 and rounded outwards at each step. -/
private def tailBits : ℕ := 0x3ccdd880c8001e66ec4064000f33762032000799bb10190003ccdd880c8001e66ec4064000f51ceb9d08007a8e75ce84003d473ae742001ea39d73a1000f51ceb9d08007a8e75ce84003d473ae742001ea39d73a1000f70a649a38007b85324d1c003dc299268e001ee14c9347000f70a649a38007b85324d1c003e3f7c7f72001f1fbe3fb9000f8fdf1fdc8007c7ef8fee4003e3f7c7f72001f1fbe3fb9000faf7b0b8a0007d7bd85c50003ebdec2e28001f5ef61714000fcf5a0c768007e7ad063b4003f3d6831da001f9eb418ed000fcf5a0c768007e7ad063b4003f3d6831da001f9eb418ed000fcf5a0c768007e7ad063b4003f3d6831da001f9eb418ed000fcf5a0c768007e7ad063b4003fc0aa20be001fe055105f000ff02a882f8007f8154417c003fc0aa20be001fe055105f00101165cccc800808b2e6664004045973332002022cb999900101165cccc800808b2e66640040cc379b8a0020661bcdc50010330de6e280081986f3714004153fee5800020a9ff72c0001054ffb96000082a7fdcb00004153fee5800020a9ff72c0001054ffb96000082a7fdcb000041de1f6a7e0020ef0fb53f00107787da9f80083bc3ed4fc0041de1f6a7e0020ef0fb53f00107787da9f80083bc3ed4fc0041de1f6a7e0020ef0fb53f00109ad16a9b80084d68b54dc00426b45aa6e002135a2d53700109ad16a9b80084d68b54dc00426b45aa6e002135a2d5370010beba554100085f5d2aa080042fae9550400217d74aa820010e2f483378008717a419bc00438bd20cde0021c5e9066f0010e2f483378008717a419bc00438bd20cde0021c5e9066f0010e2f483378008717a419bc00438bd20cde0021c5e9066f0010e2f483378008717a419bc00438bd20cde0021c5e9066f0010e2f483378008717a419bc00438bd20cde0021c5e9066f001108d5a24d8008846ad126c004423568936002211ab449b00112f0ecf808008978767c04004555d1dc4c0022aae8ee260011557477130008aaba3b8980045f0cff6240022f867fb1200117c33fd890008be19fec480045f0cff6240022f867fb1200117c33fd890008be19fec480045f0cff6240022f867fb1200117c33fd890008be19fec480045f0cff6240022f867fb120011a437f6f78008d21bfb7bc004690dfdbde0023486fedef0011cc9b909d8008e64dc84ec0047d4bdec760023ea5ef63b0011f52f7b1d8008fa97bd8ec00487894335600243c4a19ab00121e250cd580090f12866ac00487894335600243c4a19ab00121e250cd580090f12866ac00487894335600243c4a19ab00121e250cd580090f12866ac00487894335600243c4a19ab0012487b79798009243dbcbcc004921ede5e6002490f6f2f30012487b79798009243dbcbcc004921ede5e6002490f6f2f30012487b79798009243dbcbcc0049cf63d4dc0024e7b1ea6e00129f6c338c80094fb619c64004a7db0ce3200253ed867190012cb6c24af800965b61257c004bde8c1ff80025ef460ffc0012f7a307fe00097bd183ff0004bde8c1ff80025ef460ffc0012f7a307fe00097bd183ff0004bde8c1ff80025ef460ffc001324f2c62f800992796317c004d49efc4160026a4f7e20b0013527bf1058009a93df882c004d49efc4160026a4f7e20b0013527bf1058009a93df882c004d49efc4160026a4f7e20b0013527bf1058009a93df882c004e059b21a4002702cd90d200138166c8690009c0b364348004e059b21a4002702cd90d200138166c8690009c0b364348004e059b21a4002702cd90d20013b184cb618009d8c265b0c004ec6132d860027630996c30013b184cb618009d8c265b0c004ec6132d860027630996c30013b184cb618009d8c265b0c004ec6132d860027630996c30013b184cb618009d8c265b0c004f8d9424be0027c6ca125f0013e365092f8009f1b28497c00505729cf2e00282b94e797001415ca73cb800a0ae539e5c00505729cf2e00282b94e797001415ca73cb800a0ae539e5c005125022f800028928117c0001449408be0000a24a045f000051f508ee1c0028fa84770e00147d423b87000a3ea11dc380051f508ee1c0028fa84770e0014b21980f9800a590cc07cc0052c86603e60029643301f30014b21980f9800a590cc07cc0052c86603e60029643301f30014e815a4d8000a740ad26c00053a05693600029d02b49b000151ea7cc4b800a8f53e625c00547a9f312e002a3d4f989700151ea7cc4b800a8f53e625c0055587e60ec002aac3f30760015561f983b000aab0fcc1d80055587e60ec002aac3f307600158e82be36000ac7415f1b000563a0af8d8002b1d057c6c00158e82be36000ac7415f1b000563a0af8d8002b1d057c6c0015c828e7da800ae41473ed4005720a39f6a002b9051cfb50015c828e7da800ae41473ed4005720a39f6a002b9051cfb50015c828e7da800ae41473ed400580dc94100002c06e4a080001603725040000b01b92820000580dc94100002c06e4a080001603725040000b01b92820000590060760a002c80303b05001640181d82800b200c0ec1400590060760a002c80303b05001640181d82800b200c0ec1400590060760a002c80303b0500167e828a68800b3f41453440059fa0a29a2002cfd0514d100167e828a68800b3f41453440059fa0a29a2002cfd0514d10016be657843000b5f32bc218005af995e10c002d7ccaf0860016be657843000b5f32bc218005bfdae50c0002dfed728600016ff6b9430000b7fb5ca180005d04e09912002e82704c89001741382644800ba09c13224005d04e09912002e82704c89001741382644800ba09c13224005d04e09912002e82704c89001741382644800ba09c13224005e15b77fe4002f0adbbff20017ca0dc018000be506e00c0005f28370060002f941b80300017ca0dc018000be506e00c000603fc7cbc800301fe3e5e400180ff1f2f2000c07f8f979000603fc7cbc800301fe3e5e4001857238915800c2b91c48ac00615c8e24560030ae47122b00189f38958c800c4f9c4ac6400639f03db480031cf81eda40018e7c0f6d2000c73e07b69000639f03db480031cf81eda40018e7c0f6d2000c73e07b69000639f03db480031cf81eda40019329a8bbc000c994d45de00064ca6a2ef00032653517780019329a8bbc000c994d45de00064ca6a2ef00032653517780019329a8bbc000c994d45de00064ca6a2ef000326535177800198062440b000cc0312205800673aad211000339d5690880019ceab4844000ce755a4220006877eacb9a00343bf565cd001a1dfab2e6800d0efd59734006877eacb9a00343bf565cd001a6edd7c12000d376ebe0900069bb75f0480034ddbaf824001a6edd7c12000d376ebe090006b057f1fa6003582bf8fd3001b146f5cef800d8a37ae77c006c51bd73be003628deb9df001b146f5cef800d8a37ae77c006da4bda7a60036d25ed3d3001b692f69e9800db497b4f4c006da4bda7a60036d25ed3d3001bbfad4314800ddfd6a18a4006efeb50c5200377f5a8629001bbfad4314800ddfd6a18a4006efeb50c5200377f5a8629001bbfad4314800ddfd6a18a4007064c4f888003832627c44001c19313e22000e0c989f110007064c4f888003832627c44001c749959b7800e3a4cacdbc00734298fd1e0039a14c7e8f001cd0a63f47800e68531fa3c00734298fd1e0039a14c7e8f001d2eac1776800e97560bbb40074bab05dda003a5d582eed001d2eac1776800e97560bbb400763aed286a003b1d769435001d8ebb4a1a800ec75da50d400763aed286a003b1d769435001d8ebb4a1a800ec75da50d400763aed286a003b1d769435001df255d5f2800ef92aeaf940077c95757ca003be4ababe5001df255d5f2800ef92aeaf94007960a46bd8003cb05235ec001e58291af6000f2c148d7b0007960a46bd8003cb05235ec001e58291af6000f2c148d7b0007960a46bd8003cb05235ec001e58291af6000f2c148d7b0007960a46bd8003cb05235ec001e58291af6000f2c148d7b0007960a46bd8003cb05235ec001ec51d8eb3000f628ec7598007ccba243a2003e65d121d1001f32e890e8800f997448744007ccba243a2003e65d121d1001f32e890e8800f997448744007ccba243a2003e65d121d1001f32e890e8800f997448744007e97c1e9b0003f4be0f4d8001fa5f07a6c000fd2f83d360007e97c1e9b0003f4be0f4d800201bbb1d7880100ddd8ebc400806eec75e2004037763af10020936b2178801049b590bc400824dac85e2004126d642f10020936b2178801049b590bc400824dac85e2004126d642f100210f09bba900108784ddd4800843c26eea400421e13775200218cb255158010c6592a8ac008632c9545600431964aa2b00218cb255158010c6592a8ac008632c9545600431964aa2b00220e966e130011074b3709800883a59b84c00441d2cdc2600220e966e130011074b3709800883a59b84c00441d2cdc2600220e966e130011074b3709800883a59b84c00441d2cdc260022973d5edd80114b9eaf6ec008a5cf57b7600452e7abdbb00232243610a00119121b0850008eb9fb752c00475cfdba960023ae7edd4b0011d73f6ea580090f4c6265a00487a63132d00243d31899680121e98c4cb40090f4c6265a00487a63132d00243d31899680121e98c4cb40093441646480049a20b23240024d105919200126882c8c900093441646480049a20b2324002568e1a9948012b470d4ca40095a386a652004ad1c35329002603856e94001301c2b74a000980e15ba50004c070add28002603856e94001301c2b74a0009a89e7b190004d44f3d8c8002742e8f2978013a174794bc009d0ba3ca5e004e85d1e52f002742e8f2978013a174794bc009d0ba3ca5e004e85d1e52f002742e8f2978013a174794bc009fac390c16004fd61c860b002894cf7d9280144a67bec9400a2533df64a0051299efb25002894cf7d9280144a67bec9400a2533df64a0051299efb25002894cf7d9280144a67bec9400a51bdefb9200528def7dc9002946f7bee48014a37bdf72400a51bdefb9200528def7dc9002946f7bee48014a37bdf72400a80137bc6e0054009bde37002a004def1b80150026f78dc00aaf594223a00557aca111d002abd65088e80155eb28447400aaf594223a00557aca111d002abd65088e80155eb28447400ae095e9330005704af4998002b8257a4cc0015c12bd266000ae095e9330005704af4998002c4d8252b0801626c12958400b136094ac200589b04a561002d1cfca57c80168e7e52be400b473f295f2005a39f94af9002d1cfca57c80168e7e52be400b7ccc5f0c4005be662f862002df3317c310016f998be18800b7ccc5f0c4005be662f862002ed07602c98017683b0164c00bb41d80b26005da0ec0593002ed07602c98017683b0164c00bb41d80b26005da0ec0593002fb7b336610017dbd99b30800bedeccd984005f6f666cc2002fb7b336610017dbd99b30800c29b778af400614dbbc57a0030a6dde2bd0018536ef15e800c66e30507600633718283b0032930e6809801949873404c00ca4c39a0260065261cd0130032930e6809801949873404c00ca4c39a0260065261cd0130032930e6809801949873404c00ce65e39b52006732f1cda900339978e6d48019ccbc736a400ce65e39b52006732f1cda90034a97cf1e4801a54be78f2400d2a5f3c792006952f9e3c90034a97cf1e4801a54be78f2400d2a5f3c792006952f9e3c90034a97cf1e4801a54be78f2400d2a5f3c792006952f9e3c90034a97cf1e4801a54be78f2400d7483e835c006ba41f41ae0035d20fa0d7001ae907d06b800dc090ce872006e0486743900383663a969001c1b31d4b4800e0d98ea5a400706cc752d20039729900f4001cb94c807a000e5ca6403d00072e53201e80039729900f4001cb94c807a000e5ca6403d00072e53201e80039729900f4001cb94c807a000e5ca6403d00072e53201e80039729900f4001cb94c807a000eb36fbbb1000759b7ddd88003acdbeeec4001d66df7762000eb36fbbb1000759b7ddd88003acdbeeec4001d66df7762000eb36fbbb1000759b7ddd88003c41dc62cd801e20ee3166c00f6ed2accb0007b76956658003dbb4ab32c001edda55996000fcfececb02007e7f676581003f3fb3b2c0801f9fd9d960400fcfececb02007e7f6765810040d5805ff380206ac02ff9c0109c56e30a40084e2b718520042715b8c29002138adc61480109c56e30a40084e2b718520044203853648022101c29b24011080e14d9200884070a6c90044203853648022101c29b2401178dbdd13a008bc6dee89d0045e36f744e8022f1b7ba27401178dbdd13a008bc6dee89d0047bc7b08588023de3d842c4011ef1ec2162008f78f610b10047bc7b08588023de3d842c4011ef1ec2162008f78f610b10047bc7b08588023de3d842c40126f6637a7a00937b31bd3d004bc7565cda0025e3ab2e6d0012f1d59736800978eacb9b4004bc7565cda0025e3ab2e6d00137b12d5700009bd896ab80004dec4b55c00026f625aae0001409262888400a049314442005266f4d7bd8029337a6bdec01499bd35ef600a4cde9af7b0054be404442002a5f20222100152f901110800a97c8088840054be404442002a5f20222100152f901110800a97c8088840054be404442002a5f20222100152f901110800a97c80888400575ba6771e002badd33b8f0015d6e99dc7800aeb74cee3c00575ba6771e002badd33b8f0015d6e99dc7800aeb74cee3c00575ba6771e002badd33b8f0015d6e99dc7800aeb74cee3c005a4c37140b002d261b8a0580175308d6e2c00ba9846b716005d4c235b8b002ea611adc580181b0e3445200c0d871a22900639d2630390031ce93181c8018e7498c0e400c73a4c607200639d2630390031ce93181c8018e7498c0e400c73a4c607200639d2630390031ce93181c8019cab5a529200ce55ad2949006accf813aa0035667c09d5001ab33e04ea800d599f02754006accf813aa0035667c09d5001bac2f21ed800dd61790f6c006eb0bc87b60037585e43db001bac2f21ed800dd61790f6c0072dd57633700396eabb19b801cb755d8cdc00e5baaec66e00773f09624d003b9f84b126801dcfc25893400ee7e12c49a00773f09624d003b9f84b126801efe06b62e200f7f035b171007bf81ad8b8803dfc0d6c5c401efe06b62e200f7f035b1710081132abce9804089955e74c02194636b6c6010ca31b5b630086518dadb1804328c6d6d8c02194636b6c6010ca31b5b630086518dadb1804328c6d6d8c02194636b6c6010ca31b5b63008c58096fe280462c04b7f14024a2f8a4766012517c523b300928be291d9804945f148ecc024a2f8a4766012517c523b30099548412a6804caa4209534026552104a9a0132a908254d00a08c437ad680504621bd6b40282310deb5a01411886f5ad00a08c437ad680504621bd6b40282310deb5a01411886f5ad00a08c437ad680504621bd6b40282310deb5a01411886f5ad00a08c437ad680504621bd6b402a6a8e3edbc01535471f6de00a9aa38fb6f0054d51c7db7802cdda7f6c780166ed3fb63c00bda1acb8bb805ed0d65c5dc02f686b2e2ee017b4359717700c89ad4543c00644d6a2a1e00350115b718801a808adb8c400d40456dc62006a022b6e31003818f10e1a001c0c78870d000e063c43868007031e21c34003818f10e1a001c0c78870d000e063c43868007031e21c34003bc58d7fc3001de2c6bfe1800ef1635ff0c00778b1aff86003bc58d7fc3001de2c6bfe1800fffc48e368807ffe2471b4403fff1238da201fff891c6d10112a3885c57808951c42e2bc044a8e21715e02254710b8af0112a3885c57808951c42e2bc04a1f00c48b80250f806245c013f93ff892d809fc9ffc496c04fe4ffe24b6027f27ff125b015982f70f8c80acc17b87c6405660bdc3e3202b305ee1f19015982f70f8c80acc17b87c6405e330c1964002f19860cb20019a3d9d575000cd1eceaba800668f6755d4003347b3aaea0019a3d9d575000cd1eceaba80070ebccbb84a03875e65dc2501c3af32ee1280e1d79977094070ebccbb84a03875e65dc2501f8628471fb80fc314238fdc07e18a11c7ee03f0c508e3f702375897e1e3011bac4bf0f1809f2661266f404f93309337a027c998499bd013e4cc24cde80b468bb650b205a345db285902d1a2ed942c8168d176ca1640b468bb650b205a345db2859034ac6b5bd8781a5635adec3c0f54cdea007607aa66f5003b03d5337a801d81ea99bd400ec0f54cdea007607aa66f5003b04b1449266960258a249334b012c512499a5809628924cd2c05f3bf7b462482f9dfbda31241e1a46d13ce20f0d23689e71078691b44f3883c348da279c428ddab3a97c4146ed59d4be20df986fe038f86fcc37f01c7c37e61bf80e3e1bf30dfc071f174159a7391c8ba0acd39c8e4a5c7da31e47252e3ed18f2395bf8ffb3f20066d46a2661000000000000000000000000000

def pn (p : ℕ) : ℕ := (primeBits >>> (10*p)) % 1024

def mb (p : ℕ) : ℕ :=
  if p ≤ 997 then (tailBits >>> (49*p)) % 562949953421312 else 452250000000000

private def tableRow (p : ℕ) : Prop :=
  pn p = (if 2 ≤ p+1 ∧ Nat.minFac (p+1) = p+1 then p+1 else pn (p+1)) ∧
  mb p ≤ mb (p+1) + (if 2 ≤ p ∧ Nat.minFac p = p then 1000000000000000/(p*p) else 0)

private instance tableRowDec (p : ℕ) : Decidable (tableRow p) := by
  unfold tableRow
  infer_instance

private def scanRows : ℕ → ℕ → Bool
  | 0, p => if p < 997 then decide (tableRow p) else true
  | i+1, p => scanRows i p && scanRows i (p+2^i)

set_option maxHeartbeats 2200000 in
private theorem table_checked : scanRows 10 2 = true := by decide +kernel

private theorem scanRows_spec (i n p : ℕ) (hl : n ≤ p) (hu : p < n + 2^i)
    (hp : p < 997) (hs : scanRows i n = true) : tableRow p := by
  induction i generalizing n with
  | zero =>
    have : n = p := by rw [pow_zero] at hu; omega
    simpa [scanRows,this,hp] using hs
  | succ i ih =>
    rw [scanRows, Bool.and_eq_true] at hs
    rw [pow_succ] at hu
    by_cases h : p < n + 2^i
    · exact ih n hl h hs.1
    · exact ih (n+2^i) (by omega) (by omega) hs.2

private theorem table_spec (p : ℕ) (hp : 2 ≤ p) (hp' : p < 997) : tableRow p :=
  scanRows_spec 10 2 p hp (by norm_num; omega) hp' table_checked

private theorem pn_aux (k p : ℕ) (h : p+k = 996) (hp : 2 ≤ p) :
    (pn p).Prime ∧ p < pn p ∧ (∀ r : ℕ, p < r → r < pn p → ¬ r.Prime) := by
  induction k generalizing p with
  | zero =>
    have hp' : p = 996 := by omega
    rw [hp', show pn 996 = 997 by decide +kernel]
    exact ⟨by rw [Nat.prime_def_minFac]; decide +kernel, by decide, fun r hr hr' => by omega⟩
  | succ k ih =>
    have ht := (table_spec p hp (by omega)).1
    simp only [← Nat.prime_def_minFac] at ht
    rw [ht]
    split
    · exact ⟨by assumption, by omega, fun r hr hr' => by omega⟩
    · rename_i hn
      obtain ⟨h1,h2,h3⟩ := ih (p+1) (by omega) (by omega)
      refine ⟨h1, by omega, ?_⟩
      intro r hl hu
      rcases eq_or_lt_of_le (show p+1 ≤ r by omega) with he|hlt
      · exact he ▸ hn
      · exact h3 r hlt hu

theorem pn_spec (p : ℕ) (hp : p.Prime) (hp' : p < 997) :
    (pn p).Prime ∧ p < pn p ∧ (∀ r : ℕ, p < r → r < pn p → ¬ r.Prime) :=
  pn_aux (996-p) p (by omega) hp.two_le


private theorem mb_step (p : ℕ) (hp : 2 ≤ p) (hlim : p < 997) :
    (mb p:ℚ)/1000000000000000 ≤
      (if p.Prime then (1:ℚ)/p^2 else 0) + (mb (p+1):ℚ)/1000000000000000 := by
  have ht := (table_spec p hp hlim).2
  simp only [← Nat.prime_def_minFac] at ht
  by_cases hh : p.Prime
  · rw [if_pos hh] at ht ⊢
    have hc : (mb p:ℚ) ≤ (mb (p+1):ℚ) + ((1000000000000000/(p*p):ℕ):ℚ) := by
      exact_mod_cast ht
    have hp0 : 0 < (p:ℚ) := by exact_mod_cast hh.pos
    have hd : ((1000000000000000/(p*p):ℕ):ℚ) / 1000000000000000 ≤ (1:ℚ)/p^2 := by
      apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
      rw [one_mul, pow_two]
      exact_mod_cast Nat.div_mul_le_self 1000000000000000 (p*p)
    linarith only [hc,hd]
  · rw [if_neg hh, add_zero] at ht
    rw [if_neg hh, zero_add]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ht) (by norm_num)

theorem mb_spec (p x : ℕ) (hp : 2 ≤ p) :
    (∑ q ∈ (Icc p x).filter Nat.Prime, (1:ℚ)/q^2) ≤ (mb p:ℚ)/1000000000000000 := by
  induction p, hp using Nat.le_induction with
  | base =>
    rw [show mb 2 = 452250000000000 by decide +kernel]
    exact (sqsum x).trans (by norm_num)
  | succ p hp ih =>
    by_cases hlim : p < 997
    · by_cases hx : p ≤ x
      · have heq : Icc p x = insert p (Icc (p+1) x) := by
          ext q
          simp only [mem_insert, mem_Icc]
          omega
        rw [sum_filter, heq, sum_insert (by simp)] at ih
        rw [sum_filter]
        exact le_of_add_le_add_left (ih.trans (mb_step p hp hlim))
      · rw [Icc_eq_empty_of_lt (by omega : x < p+1), filter_empty, sum_empty]
        positivity
    · rw [mb, if_neg (by omega : ¬ p + 1 ≤ 997)]
      have hs : (Icc (p+1) x).filter Nat.Prime ⊆ (Icc 2 x).filter Nat.Prime := by
        intro q hq
        obtain ⟨hb,hq⟩ := mem_filter.mp hq
        obtain ⟨hl,hu⟩ := mem_Icc.mp hb
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,hq⟩
      exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
        ((sqsum x).trans (by norm_num))

end OMA.A342100

namespace OMA.A342100

def smallFac (n : ℕ) : ℕ :=
  (1580822044995798475846850134235838459226384614150721706168042333813802353943127968426968132352287446209135691043470954536570045549463107354377935228511755336215246168272162083412312867677749658891514430173125493618570418584145640119215884026305410759727593640526813888640 >>> (7*n)) % 128

set_option maxHeartbeats 600000 in
private theorem smallFac_check : ∀ i : Fin 128, smallFac (i.val+1) = Nat.minFac (i.val+1) := by
  decide +kernel

theorem smallFac_spec (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 128) : smallFac n = n.minFac := by
  have h := smallFac_check ⟨n-1, by omega⟩
  change smallFac (n-1+1) = Nat.minFac (n-1+1) at h
  rwa [Nat.sub_add_cancel hn] at h

end OMA.A342100

namespace OMA.A342100

private theorem rough_succ_iff {p m : ℕ} (hm : 1 ≤ m) (hp : p.Prime) :
    Rough (p+1) m ↔ Rough p m ∧ ¬ p ∣ m := by
  constructor
  · intro h
    exact ⟨fun q hq => Nat.le_of_succ_le (h q hq), fun hd =>
      (Nat.lt_irrefl p) (h p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))⟩
  · rintro ⟨h,hn⟩ q hq
    have hc := h q hq
    have he : p ≠ q := by
      rintro rfl
      exact hn (Nat.mem_primeFactors.mp hq).2.1
    omega

private theorem rough_composite {p : ℕ} (hp : ¬ p.Prime) :
    Rough (p+1) = Rough p := by
  funext m
  apply propext
  constructor
  · exact fun h q hq => Nat.le_of_succ_le (h q hq)
  · intro h q hq
    have hc := h q hq
    have he : p ≠ q := by
      rintro rfl
      exact hp (Nat.mem_primeFactors.mp hq).1
    omega

theorem roughsplit (p x : ℕ) (hp : p.Prime) :
    ((Finset.Icc 1 x).filter (Rough p)).card =
    ((Finset.Icc 1 x).filter (Rough (p+1))).card +
    ((Finset.Icc 1 (x/p)).filter (Rough p)).card := by
  let s := (Finset.Icc 1 x).filter (Rough p)
  have he : s.filter (fun m => ¬ p ∣ m) = (Finset.Icc 1 x).filter (Rough (p+1)) := by
    ext m
    simp only [s, Finset.mem_filter, Finset.mem_Icc]
    by_cases hm : 1 ≤ m
    · rw [rough_succ_iff hm hp, and_assoc]
    · simp [hm]
  have hc : ((Finset.Icc 1 (x/p)).filter (Rough p)).card =
      (s.filter (fun m => p ∣ m)).card := by
    apply Finset.card_bij (fun m _ => m*p)
    · intro m hm
      obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm,hx⟩ := Finset.mem_Icc.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hm hp.pos,(Nat.le_div_iff_mul_le hp.pos).mp hx⟩,?_⟩,dvd_mul_left _ _⟩
      intro q hq
      rw [Nat.primeFactors_mul (by omega) hp.ne_zero, hp.primeFactors] at hq
      rcases Finset.mem_union.mp hq with hq|hq
      · exact hr q hq
      · exact le_of_eq (Finset.mem_singleton.mp hq).symm
    · intro m _ n _ heq
      exact Nat.eq_of_mul_eq_mul_right hp.pos heq
    · intro m hm
      obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm,hx⟩ := Finset.mem_Icc.mp hm
      have h := Nat.div_mul_cancel hd
      have hn : m / p ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at h
        omega
      refine ⟨m/p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr hn,Nat.div_le_div_right hx⟩,?_⟩,h⟩
      exact fun q hq => hr q (Nat.primeFactors_mono ⟨p,h.symm⟩ (by omega) hq)
  rw [← he, hc, add_comm, Finset.card_filter_add_card_filter_not]

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem proper_factor (m d : ℕ) (hd : d ∈ m.divisors) (hne : d ≠ m) :
    ∃ q ∈ m.primeFactors, d*q ∣ m := by
  obtain ⟨hd,hm⟩ := Nat.mem_divisors.mp hd
  obtain ⟨t,ht⟩ := hd
  have ht1 : t ≠ 1 := by
    intro he
    rw [he,mul_one] at ht
    exact hne ht.symm
  obtain ⟨q,hq,hqt⟩ := Nat.exists_prime_and_dvd ht1
  have h : d*q ∣ m := ht.symm ▸ Nat.mul_dvd_mul_left d hqt
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,dvd_trans (dvd_mul_left _ _) h,hm⟩,h⟩

private theorem proper_bound (m q : ℕ) (hq : q ∈ m.primeFactors) :
    (∑ d ∈ m.divisors.filter (fun d => d*q ∣ m), (d:ℚ)) ≤
      ((σ 1 m:ℕ):ℚ) * (1/q) := by
  have hp := (Nat.mem_primeFactors.mp hq).1.pos
  have hp' : (0:ℚ) < q := by exact_mod_cast hp
  rw [← mul_div_assoc, mul_one, le_div_iff₀ hp', Finset.sum_mul, sigma_one_apply,
    Nat.cast_sum]
  let D := m.divisors.filter (fun d => d*q ∣ m)
  have sub : D.image (fun d => d*q) ⊆ m.divisors := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
    exact Nat.mem_divisors.mpr
      ⟨(Finset.mem_filter.mp hd).2,(Nat.mem_primeFactors.mp hq).2.2⟩
  have inj : Set.InjOn (fun d : ℕ => d*q) (D : Set ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp h
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z : ℚ))
    sub (fun _ _ _ => Nat.cast_nonneg _)
  rw [Finset.sum_image inj] at le
  simpa only [D, Nat.cast_mul] using le


theorem eligible_of_abundant (p m : ℕ) (h : ℚ) (hm : 1 ≤ m) (hr : Rough p m)
    (_hh : 0 ≤ h) (ha : 2*m ≤ h*(σ 1 m : ℕ)) : eligible p (1-h/2) m := by
  refine ⟨hr,?_⟩
  have hn : m ≠ 0 := by omega
  have hs : (0:ℚ) < (σ 1 m:ℕ) := by exact_mod_cast sigma_pos 1 m hn
  have hu : ((σ 1 m:ℕ):ℚ) - m ≤
      ((σ 1 m:ℕ):ℚ) * (∑ q ∈ m.primeFactors, (1:ℚ)/q) := by
    calc
      _ = ∑ d ∈ m.divisors.erase m, (d:ℚ) := by
        rw [sigma_one_apply,Nat.cast_sum,← Finset.add_sum_erase _ _
          (Nat.mem_divisors.mpr ⟨dvd_refl m,hn⟩)]
        ring
      _ ≤ ∑ d ∈ m.divisors.erase m,
          ∑ q ∈ m.primeFactors, if d*q ∣ m then (d:ℚ) else 0 := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hd
        obtain ⟨q,hq,hqd⟩ := proper_factor m d hd hne
        have hle := Finset.single_le_sum
          (f:=fun r => if d*r ∣ m then (d:ℚ) else 0)
          (fun r _ => by split <;> positivity) hq
        simpa [hqd] using hle
      _ ≤ _ := by
        rw [Finset.sum_comm,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro q hq
        rw [← Finset.sum_filter]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
          (fun _ _ _ => by positivity)) (proper_bound m q hq)
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith

end OMA.A342100

namespace OMA.A342100

/-- The dyadic table has 33 columns and one row per sieve stage. Each
entry is a 30-bit integer giving a rational bound scaled by 10^9. -/
private def dUp : ℕ := 0x6bd108e1af5beac6bdf0ff1afa7b646bf923b1b03fd006c328771b1aa9886cc05571b4a1acc6d8c2fb1b7c6da06e7ca0d1bcae70c700d3651c4f8ce072435de1cf464707935f05204e5b2888832c124acaf9c9e7e82d279fa0b49e7e82d279fa0b49e7e82d279fa0b49e7e82d279fa0b4ee6b28077359403b9aca001b28f2dc6ca943d1b2c32f06cbabe91b320df06cdca901b3eda846d2e0771b5fe0206de51f11b91c19c6ea8b451bcc18606fda4111c2d53b071e63671cbacd7473dfd911e510a3c814787e2224432892c029a27a2c0d09e8b03427a2c0d09e8b03427a2c0d09e8b03427a2c0d09e8b0343b9aca01dcd6500ee6b28006d7f6591b611ed46d8b8a21b653bc46da189a1b6d14106dd0bcc1b7fe48c6e4b8d61bab34e06f0c2f81bdafc1c6fefa451c258a74716bed11ca5824c739adcf1d23ca3879618162055a344889fd5424b39e489e9860927a618249e9860927a618249e9860927a618249e9860927a61824ee6b28077359403b9aca001b9e1fc86e7d2bd1ba0edf06e8c8221ba60e0c6ea94791bb0cebc6eee04d1bcd041c6f907461bfb3d18704a8b71c327210716c8a11c8f1710735ed791d18dfbc75577221e64c1488169934222ca5d892e0b3027aa627c9ea989f27aa627c9ea989f27aa627c9ea989f27aa627c9ea989f3b9aca01dcd6500ee6b28006f7d37b1be05f686f878771be3edb46f9a9451bea81a06fc191b1bfa188870288771c1ff6d470d96471c4d2f5871af5941c938d047317dda1d0c9c387536eb21d8aa10c79d77aa205f827488c6c7424bd15689ebc12027af04809ebc12027af04809ebc12027af04809ebc12027af0480ee6b28077359403b9aca001c2259ec708d4b11c24b58c709a6d21c29200470b277b1c31ee3870eab721c494750717748e1c73733c7226dd01ca730747337a301cfec19c750d8be1d847610770515b1e8baa7081934852236ef709308bc327b3d62c9ecf58b27b3d62c9ecf58b27b3d62c9ecf58b27b3d62c9ecf58b3b9aca01dcd6500ee6b280071a2d431c6995e871ab6561c6c98f471bbb4f1c7213b871db5c51c7ea84c722f57c1c9f09f872cf88d1cc98e5873973851d0b7e2074ead7b1d7d3fec76f91d71dfaff6c7a9b5fa206a8e9c88f265224c7b37c9ee43f427b90fd09ee43f427b90fd09ee43f427b90fd09ee43f427b90fd0ee6b28077359403b9aca001cb1322c72c7f0c1cb3214c72d2ee31cb6e20872e6e821cbdf95c73139f71cd0b54c738a2ea1cf69728742ea1a1d26a878752d2c21d78d98476e50641dfa3d2878db7621ec72eb481c21a422427e289335c8e27be82409efa09027be82409efa09027be82409efa09027be82409efa0903b9aca01dcd6500ee6b280073f5ee71cfe2f8873fcdb51d00abd0740a9781d0536dc7423e591d0f0d84746602e1d29eafc74f48541d51914c75ad1211d8ece8876ea88f1df8d1f478e70601e7649c47bb6b32207700a0892391724d3b0b09f11c4f27c4713c9f11c4f27c4713c9f11c4f27c4713c9f11c4f27c4713cee6b28077359403b9aca001d5198d47548da71d531f807551b761d563a9475622671d5bd32c75843961d6a208075e3f7d1d8b4bf4767c30d1db754bc7766b451e039e7078fd8c91e80466c7af2d881f1ce50881fad7e22508404936c94027cb8edc9f2e3b727cb8edc9f2e3b727cb8edc9f2e3b727cb8edc9f2e3b73b9aca01dcd6500ee6b280076b3acb1dad735076b8f811daf652876c41071db317cc76d7c3d1dba5ba877083cd1dcf432877826031df39be478297e31e2b7038794d7221e8c89c87b358231f09b7387d54b2b20879678896535024e3bfb89f4f32227d3cc889f4f32227d3cc889f4f32227d3cc889f4f32227d3cc88ee6b28077359403b9aca001e0e1f2c783a4b41e0f407878410391e11b220784e4711e1607ec7866c911e20144878ae24d1e3bd86479385931e6341687a0be781ea8c70c7b7cedc1f2005707d710a41f963b9c824596d2263040893b516627dcf0989f73c2627dcf0989f73c2627dcf0989f73c2627dcf0989f73c263b9aca01dcd6500ee6b280079e33811e792df479e6fd11e7a98b079ef6a21e7d8ac879feb0a1e82a5947a1ef9a1e914f907a820e21eb1eb447b157141ee3a0607c1c87e1f3aa4987ded8631fb784987f8c44d209ce80089b9af524f8786c9f9ee5d27e7b9749f9ee5d27e7b9749f9ee5d27e7b9749f9ee5d27e7b974ee6b28077359403b9aca001ee816987ba192f1ee8dc307ba64241eeaa35c7bb0a261eee0a747bc1bbd1ef45b747befece1f0a0c007c6a5e21f2c42107d241d01f6a2cb87e6aa191fdb5804805d81b2038a8e082a4527227a7d3094114d227f327549fcc9d527f327549fcc9d527f327549fcc9d527f327549fcc9d53b9aca01dcd6500ee6b28007d7f52e1f6012987d81c951f6102dc7d879571f633ea07d93ded1f66e3707da6f1f1f6f4d2c7df0a591f8bcb947e6e5201fb6c4047f55a5b2002b01c810d487207f3f48826973e20b6c52c8a204362511ad24a00036628000d98a00036628000d98a00036628000d98a00036628000d98ee6b28077359403b9aca001fe59c807f973c31fe61ee47f9a6141fe757a07fa1ffe1fea0a987faf2d51fee39e47fcb1ef1ffd9480802f8e3201aabc080cf25c2050af9881ecd0120b849fc83d06d1210f012884a572522a5ef4894876c7280fbc64a03ef19280fbc64a03ef19280fbc64a03ef19280fbc64a03ef193b9aca01dcd6500ee6b280081c94e120727c0c81caf5d207321e481cf0442074bb3481d85f12077adf481e7131207d73a0821958b20934698828415820b7ff4c834c5c520fac15c84d0b29216fe158862a38521a477308b511e825332d9ca0822d628208b58a0822d628208b58a0822d628208b58a0822d628208b58ee6b28077359403b9aca002111ffd484487c6211252b8844a8c821132360844fbe021151b34845a11721184ea0846ce1021223d5884b69e0213a3ee8853b5cd2167ec988631aad21c1c23887f56652217cba488c4fda23192bc8952301528358b58a0d62d628358b58a0d62d628358b58a0d62d628358b58a0d62d63b9aca01dcd6500ee6b28008727f3021ca13a48728e9721ca7800872b6c221cb7a2c8731c7421cdab14873cc8f21d1763c875adea21e069c487aedf721fda0e88851ca822355d98899876022a196a88aef31522d4c7508de9b0925645590a141eaf28507abca1c102c287040b0a1c102c287040b0a1c102c287040b0ee6b28077359403b9aca002297e5188a5fd39229810548a60f5e229886a08a63f342299bf248a6b1dd229c14548a7768322a195488aa599c22b36a708b0991b22d6bcc88bceffd231f7bc48d6b5712374cd208e352df23fa1b2c9615ae82870db24a1c36c92947ecb4a51fb2d2947ecb4a51fb2d2947ecb4a51fb2d3b9aca01dcd6500ee6b28008dd50a023754cac8dd57bf23757e9c8dd6c9f237606c08dda54523776db48de21d92379f29c8df219623825f188e2d14523972b648ea3ae423c1d64c8fa13e72423896c90f501a24553e089259a8125a9e454a2525472894951ca87e62e2a1f98b8a87e62e2a1f98b8a87e62e2a1f98b8ee6b28077359403b9aca002471621c91c59e9247172a091c61c52471a97c91c78cd24723cac91cb9362473cc1891d3a7b2476c1b491e9ae424827ea0922c10b2499e4a892b918c24ceec8c94281402523794c94ebc61255c8f2c975b8b828c0bfb8a302fee2af744bcac8624b2b21892cac8624b2b21892cac8624b3b9aca01dcd6500ee6b280096a167c25a85d8896a192625a8725096a229e25a8b3dc96a3d3925a96bd896a87fc25ab079c96b22e425af6ff096d60fd25bd0cc497225d325d9aa6c97d37d72628f5bc990891e2659119499e664026df4e2ca4ab473292ad1ccaf3bc302c543ec4b150fb12c543ec4b150fb12c543ec4ee6b28077359403b9aca002700a43c9c0299c2700aaac9c02cc92700c3089c037cc27010cb09c057262701e1989c0a58c2703ca189c17e3e270a71c09c43b1d2719c1d49c9e42d273d39e89da74ce2782b9309e6453227b87928a066b6129d53da4a754f692ca69cc0b61bd162e6af368b9abcda2e6af368b9abcda3b9aca01dcd6500ee6b2800a319eec28c67cd4a319fbe28c68350a31a30028c69c74a31ae3628c6e890a31cf8728c7bcdca3226a128ca128ca33468d28d240dca3639cd28e33238a3cb0132915ef98a4ba22629444a38a589eab29c14730abd5e532af5794cb5f92312eb9a9f0c21c570308715c0c21c570308715c0ee6b28077359403b9aca002b0a6548ac299702b0a66a4ac29a222b0a6c2cac29ce52b0a8264ac2a7022b0ac95cac2c57b2b0b9fb8ac31efa2b0e506cac476f52b170cb8ac792b42b285158ad008222b586738adb610e2b8a6b70af9a95e2cab5bd8b2ad6f62e55f4c8c01b68132a33814ca8ce0532a33814ca8ce053b9aca01dcd6500ee6b2800b6ec2d02dbb0b68b6ec2ee2dbb0c68b6ec3702dbb1070b6ec5762dbb20a4b6ecd8e2dbb5cccb6ee8502dbc1e8cb6f42792dbec9d0b70a34b2dc8a46cb73c9ce2dda4154b7c8be02e069b78b8888282e7b9688bbdf3bf2ef7cefcbcc82db31bdf418d2fd69b34bf5a6cd2fd69b34bf5a6cee6b28077359403b9aca00318aa164c62a85d318aa194c62a87a318aa280c62a8ed318aa620c62aabd318ab4a0c62b1fc318aee98c62cbac318bbbfcc632f18318ed78cc64c2f93198035cc67f65031ad1318c702f3d31d4f87cc8828513296e3d4ca5b8f53296e3d4ce120133785aaa4df334ba37ccd2e8df334ba3b9aca01dcd6500ee6b2800d9fb92a367ee4acd9fb92e367ee4dcd9fb946367ee598d9fb9a5367ee890d9fbb22367ef470d9fc111367f23ecd9fd8d1367fe1f0da037ce3682d9d8da1b3c1368c2b54da480cb36a4d58cdad1da636e205dcdd1e79937479e64dea5cfc384f56a4eb270ef3cfda508faf78873ebde21cfaf788777359403b9aca003f940ab8fe502ae3f940abcfe502b43f940aecfe502ca3f940b9cfe503223f940e64fe504853f941978fe50a0f3f9445ccfe5203b3f94f71cfe578e33f97bc60fe6db803f9ed808fea67373fb7446cff6a23f402076d50081db5406ffcfd04b77af426521d5107a76e4b4a42892d290a24b4a4289dcd6500ee6b28013de43574f790d5d3de43574f790d653de435c4f790d893de436c4f790e0d3de43b04f7910253de44bc4f7918853de48ed4f793a113de59b04f79c02d3de9cbe4f7bd89d3dfa8f74f843a613e3d9d94fa5c1713f49d624fd275894058a0850aafe25476177f53c4c8e15f5a8bd5bb30f6598b7b2577359403b9aca0077359405dcd650177359405dcd650277359411dcd65087735943ddcd651e773594f1dcd6578773597bddcd66dd7735a2e9dcd6c747735cf9ddcd82ce7736826ddcddc3677394db1dcf41d777447ab5dd4d85a77712ecdddc4bb377ac52d9e088981790b1451eb4969c7e38bad611d1ae48f0d18027bc86abee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00

private def dLow : ℕ := 0x6bb568d1aeb94706ba40e61ae5ca8c6b874e31adc8d106b550dd1acb91b86af903a1aae3fe86a662841a77962c68ec6d219e87974659633018b14584609d6a317d6a8205e66d53171be5485ac8c04160b91cc543d9f6150f67d8543d9f601c0c9b4070326d01c0c9b4070326d01c0c9b4070326d01c0c9b4070326d1b22d8fc6c851381b1ee3dc6c6f6a21b1825d06c4cc951b0c53bc6c0cdbd1af665a86b9b70b1ad4c8b06adafbf1a7dd38068c0ad819b3018863fae931874cf54609073a17e72a145da568416ffa4d859641a51583e28c560f8a31583e28c075601301d5804c075601301d5804c075601301d5804c075601301d5804c6d691e91b58d9d46d5aa751b53d08c6d413061b4b9af86d144131b3c5f3c6cc090b1b211e206c3e1701af3ea146afc0491a75050067f3f2f194ea6586312ed8187408f460dc58817b9461c5d3e43916a8f2a0574f3a615d3ce98574f3a603ab009c07919fb01e467ec07919fb01e467ec07919fb01e467ec07919fb1b991b7c6e5f5561b95d9ac6e4cd321b8fe5546e2df111b854dc86df449b1b717be06d8c25d1b51fb406ce31521b084ccc6b09c3d1a502cb866a20be191e980063379651890f2c0604c8af17a96d845c0b3d0162dab3858b6ace162dab38160203b0220f4ec0883d3b0220f4ec0883d3b0220f4ec0883d3b0220f4ec6f6b4241bd9b0146f5f9ec1bd577606f497631bce3c7c6f21ad11bc0a6506ed6d6c1ba7dc346e5d7421b804f8c6d515431b12c0186a99d6f1a05b6b065ef2ee192b194c63b899e18705674601a84f176002f85a2b7bc168adef05a2b7bc0756013808d48fb023523ec08d48fb023523ec08d48fb023523ec08d48fb1c1e5a9070757411c1bc5c4706624d1c16a4a8704b2871c0d5584701815c1bfbb9046fb9ece1bde8d886f259121ba1d5d46d927041afe67d46992cfa19dac8f066285a1194d23b0633d4eb18659e745efc00c16e9dc285ba770a16e9dc2824ae062023fcda808ff36a023fcda808ff36a023fcda808ff36a023fcda87194b3f1c645030718ba2b1c60dfe87178c4f1c5a9ce4715617e1c4eab40711410d1c38680870a44511c1593206fc99d81bb9b3ec6d6747e1ac76e7868f60e019ecd11466bf79019320e3c63216411821bac05d325ae174c96b85d325ae0b0101d809598910256624409598910256624409598910256624409598911cae187872b56661cac1f4c72a92551ca7d010729200a1c9fc61472657b61c905b0872118e51c75a67c718e5881c44a07c70422861bb71a146cb0ad51aa2405c694637c1a149b1c665b2c6192d15e06219de717b153945ec54e517b15394335a08902625a00098968002625a00098968002625a00098968002625a0073eb25c1cfa262473e45cb1cf773e873d4c251cf2248073b720e1ce7d4a4737dd3d1cd428e073182e31cb5364472693ac1c6b05dc70612da1b951f506c2cd161aba81ec69f63c619ffbf14665827718ef6b9860691e4181a479060691e40eac027409ef21a027bc86809ef21a027bc86809ef21a027bc86809ef21a1d4f4b0c753b0761d4ddda07531bc11d4a6480751e7911d43a4c874f8a761d36761474af9291d1e7528743ad221cf7c6ac7336e6c1c824eb4701e5b71b7dabe46cb3e5e1af006a469c8da81a08816865878c9188cbf1c6232fc7188cbf1c42060b102b594d00ad653402b594d00ad653402b594d00ad653402b594d076abefe1daa8a8476a73c11da895e0769b1801da445fc7682c9f1d9bb2ac7652bd11d8ae5d075f8c1c1d6f588c75706f11d37ab3473d059b1c826e286fe20cc1ba7d0c46dab77c1aed0dec6a0d62d19dcba70641e59a19079668641e59a125703100ba153102e854c40ba153102e854c40ba153102e854c40ba15311e0c86547830a641e0b9330782a3ba1e08fa24781afae1e03920477fc32c1df8b9c077bf0901de3d0147756d031dc5a528769c65c1d6bbfd0740e6d61c79b06070a3f7d1bec0b206db8ec71b0485e469779e81988c39866230e61988c39850b20d8030e80800c3a020030e80800c3a020030e80800c3a020030e808079de1461e773a3479db1581e75f66c79d27ac1e72a77079bf9381e6bdc107998f711e5e294c794c2811e4586b478e00e11e1fd84c77b59931d8f8c5c74168591cb4eef871dff091bfa2c206e41dba1ae9d8a46852d271a14b49c6852d27160203b00d3ed78034fb5e00d3ed78034fb5e00d3ed78034fb5e00d3ed781ee713487b9b5a31ee67d347b9783e1ee4c4e47b8c3551ee0b2807b7484d1ed831b87b4419f1ec6bfa87ae6d171eadc6847a70a591e72de78787e5ef1d95acc47513e961d0807847228de01c2082486de79011aa4bffc6a92fff1aa4bffc5f5e1000367ee480d9fb920367ee480d9fb920367ee480d9fb920367ee487d7c3c31f5edd307d7a6471f5e2e047d7536b1f5bd26c7d677de1f56c3447d4a0311f4c4c807d0baa91f3646f47cab1691f201a5c7c020621eb86dec78ba0bd1dddd088768376d1d230db072e561e1c12ba346cf658b1b3d962c6cf658b19ad044c0e7319b039cc66c0e7319b039cc66c0e7319b039cc66c0e7319b1fe4fe707f934fc1fe49a107f910851fe38f107f893f71fe09af47f77a0a1fda1ef07f527461fcc3b987f024bd1fb582847ead1771f91ea307d510d71ed6a36c7a17c401e48fe2c772cb8a1d6178f072eb6ab1be5b6a46f96da91be5b6a46e0a12707398cd80fe502a03f940a80fe502a03f940a80fe502a03f940a881c75f32071b43081c60d820713b6081c2bba206fa7d881b8ba5206bdf7881a22f42063b614817136e2051a824811c2dc203d3f3480a42721ff5ac487e12ff51f340d687bdc6a51e794a90783e5561d68f714724f4c31c93d30c724f4c31c93d30c2b594d1041c548c1071523041c548c1071523041c548c10715232111a330844619921115e3884449132110b9bc843fa73210ead5c843306e2109e73c841707120ff5b0c83d755420ebb85883899c320d291dc82a70cf2046f7987fd914b1fb952587cee0951ed1cd1c78acbb61d560ad075582b41d560ad075582b40e7319b012570310495c0c412570310495c0c412570310495c0c48726eda21c9a544872615b21c957d8872427a21c86ec8871dbfb21c5e5d4870e1e921c0157886eae1221b2767c86a3a1121a01f0c864f40521756de8848a35220d1dadc82565462017c5147eb83f71f07719878c93641e324d9078c93641e324d90483f807052ed9e814bb67a052ed9e814bb67a052ed9e814bb67a2297b9e88a5ea7a229791d08a5dbb2229737108a5b29e2296073c8a535942292f1408a40af3228bd2fc8a13ca2227bfee889cf1e0226a005889533eb221350e4870a79e218b5920843624720a3d3e47ff4d681f2811987ca04661f2811987ca046615aca68816b4df305ad37cc16b4df305ad37cc16b4df305ad37cc8dd49ed23751cfc8dd42f02374f1948dd327d237481e08dcfd8c23730f948dc6656236f6f788db01b92366983c8d7914b2356a3908d39cd5233ffab88c42c8c22bfffc48a4973722148cd886ab5e82104395c80bc555202f155480bc555202f15546525b3e05f5e10017d784005f5e10017d784005f5e10017d7840247152dc91c532c247141b491c4bd12471146491c396a247091d491bf98c246ed6e091b4e81246ab358919b764245f3aa09160ed92450f3c09117260242aa9888f67dc723bba3e88cfbe1622d5432088ba937215980d48566035215980d485660351ce633641a7daf1069f6bc41a7daf1069f6bc41a7daf1069f6bc496a141a25a84c5896a114c25a8389096a094a25a802f0969f1c025a74d8c9699f1d25a53ee8968d14f25a0502096696d525942c1096368702583842095aeb04252ded60943e68b24a8be0c910d56b239cb7688b1e4d822c793608b1e4d822c79360820be740d3ed78c1fca05507f281541fca05507f281541fca05527009ebc9c0270f270097d89c023f3270082a09c01ac1270042589bffc1826ff58789bf9a3a26fce9209beaccf26f648249bc3d2a26eb2fb89b889cd26cda9389a7cd882680e2ec98cb9b125d53acc94d9e4c24615528918554a24615528918554a241fc03c4f790d50883d3b4220f4ed0883d3b4220f4ed0883d3b4a319e4128c677c0a319d5c28c6711ca319a5d28c65b7ca3190ca28c612e8a316d1628c50ecca31006528c278d0a2fe55628bb53a4a2da03728aec860a279a62287d5ccca17c266282d42fc9f7535527529b8899f5de0267d778099f5de0267d778099f5de01a7daf1c2b594d10ad653442b594d10ad653442b594d12b0a6428ac298eb2b0a62b4ac298312b0a5d24ac2959b2b0a49b0ac28c862b0a034cac268ec2b08f80cac1fd972b0653b0ac0d6452affa2c4abe5bee2aedeb84ab5ce4e2ab8e604aa764d02a646648a7f38772927bdd4a49ef752927bdd4a49ef752927bdd484746b80d3ed78c34fb5e30d3ed78c34fb5e30d3ed78cb6ec2b22dbb0a9cb6ec2922dbb099cb6ec2102dbb0590b6ec00d2dbaf674b6eb8802dbabb10b6e9ac92db9cb80b6e34012db73dc4b6d2ebf2db02658b6a79542d9a81a4b5f0b9c2d6448a4b545d292d17327cb10839d2c420e74b10839d2c420e74b10839d27bc86a83b9aca00ee6b2803b9aca00ee6b2803b9aca0318aa124c62a844318aa0e8c62a827318aa000c62a7b3318a9c68c62a5e6318a8e00c629eb3318a5458c6281e031896dd0c621d783186f788c60f987317f3384c5d68703160675cc5220643135ad90c436ca130876a5cc21da97303c2728bebc2002faf0800b96fc9c1dcd65004f790d513de43544f790d513de4354d9fb921367ee47cd9fb91b367ee44cd9fb904367ee394d9fb8a8367ee0b0d9fb736367ed528d9fb16f367ea6f4d9f9a57367dee30d9f3df5367b9c70d9e15653672e81cd99ba88364f0454d91454d362c2ec4d77e4dc35df9370d6fd7b63497a32cd09dc30342770c0b2d05e017d784005f5e10017d784005f5e1003f940aa4fe502a83f940a98fe502a23f940a70fe5028e3f9409c8fe5023a3f94072cfe500ed3f93fcbcfe4fbb53f93d304fe4e6d93f932c20fe493663f909090fe3459e3f862244fde0e783f6e4ac0fd830283f2f458cfcbd1633f02b848f96c29d3d4ec124ee6b2803b9aca00bebc20027bc86a89ef21aa27bc86a93de43554f790d513de43544f790d493de43504f790d2d3de43414f790cb53de43054f790ad93de42174f7903653de3e5d4f78e5993de2f774f786e613ddf3dc4f76918d3dd05714f6f1e313d94bc44f652f113d45e184f5178613ca65124edc8d3938eca484d22ab0d2a05f2047868c00ee6b2803b9aca00ee6b28077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359403b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00

private def dIdx (p : ℕ) : ℕ := (0x207df7df79e79e79e79e79e79e79e75d75d71c6db6db69a6596596186186186185d75d75d75965965555555555144d34d34924924924514104104103cf3cf3cf38e38e34d30c30c2cb2cb2cb28a2492492492082081c71861861451041040c3082040000 >>> (6*p)) % 64

private def dPrim (i : ℕ) : ℕ := (0x167d53db6313d08f3c1a3093958ed35c402677fbbd600002bf2f5f313b1784cac2b5cf9532aa6cfa27dfc0f200000058971a1a5c1b26e726a401f6937c462b9c3460e00000000c8b33456e751e6dc181b3405d60e36c1f2dee0000000001d75e6cd57f93bb8f7cba04c033ccd527ce600000000000467c2cfc0981c1216b2c9043055a7138320000000000000af2fa8f8a2d02a93ae69c9f8987d5efe000000000000001bc0946e5bb173bc25c4b8131ab10260000000000000000493e3b3316f15babef8dc622959e6000000000000000000d2ad3fdadd5191c088c8b2b9c560000000000000000000289cc55e9fde5ff3c401ad3f92000000000000000000000839acd59846f644d034300ce00000000000000000000001cd849101d06e161897b65e000000000000000000000000680107702ef85b83bd3b2000000000000000000000000018d63744d1e73fe25366000000000000000000000000000683ba8ff3e8b8a015e00000000000000000000000000001c443f2f861d29c3a00000000000000000000000000000088886ffdb34469200000000000000000000000000000002e7ab3bddafc0e00000000000000000000000000000000114b6c8e15f2a00000000000000000000000000000000006bfc675e31a000000000000000000000000000000000002eb25636920000000000000000000000000000000000001819faf2e00000000000000000000000000000000000000d4c208600000000000000000000000000000000000000094016a00000000000000000000000000000000000000007ca2e00000000000000000000000000000000000000000754e0000000000000000000000000000000000000000009060000000000000000000000000000000000000000000d200000000000000000000000000000000000000000001e000000000000000000000000000000000000000000006000000000000000000000000000000000000000000002000000000000000000000000000000000000000000001 >>> (180*i)) % (2^180)

private def dShift (i : ℕ) : ℕ := (0x87777777777777666666655555443321 >>> (4*i)) % 16

private def dRead (A i j : ℕ) : ℕ := (A >>> (30*(33*i+j))) % 1073741824

def ru (p j : ℕ) : ℕ := dRead dUp (dIdx (min p 132)) (min j 32)

end OMA.A342100

namespace OMA.A342100

private def dAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && dAll f n

private def dSmall (i : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, x, c =>
    let y := x + 1
    let d := if Nat.gcd (dPrim i) y == 1 then c + 1 else c
    let j := Nat.log2 y
    decide (y * dRead dLow i j ≤ d * 1000000000) &&
      decide (d * 1000000000 ≤ y * dRead dUp i j) &&
      dSmall i n y d

private def dMono (i j : ℕ) : Bool :=
  decide (dRead dLow i j ≤ dRead dLow i (j+1)) &&
  decide (dRead dUp i (j+1) ≤ dRead dUp i j)

private def dLarge (p i k j : ℕ) : Bool :=
  let z := 2^j
  let a := j - dShift i
  decide (2^a * p ≤ z) &&
  decide (dRead dLow k j = 0 ∨ dRead dLow k j * p + dRead dUp i a ≤ dRead dLow i j * p) &&
  decide (dRead dUp i j * (p*z) ≤ dRead dUp k j * (p*z) + dRead dLow i a * (z-p))

private def dStep (p : ℕ) : Bool :=
  let i := dIdx p
  let k := dIdx (p+1)
  if p.Prime then
    (dPrim k == dPrim i * p) &&
    dAll (dMono k) 10 &&
    dAll (fun j => dLarge p i k (j+10)) 23 &&
    dSmall k 1023 0 0
  else i == k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem dChecked :
    dAll (fun p => dStep (p + 2)) 130 = true := by decide +kernel

end OMA.A342100

namespace OMA.A342100

private def dCount (p x : ℕ) : ℕ := ((Finset.Icc 1 x).filter (Rough p)).card

private def dBounds (p i j x : ℕ) : Prop :=
  x * dRead dLow i j ≤ dCount p x * 1000000000 ∧
  dCount p x * 1000000000 ≤ x * dRead dUp i j

private def dExact (p : ℕ) : Prop :=
  ∀ x : ℕ, 1 ≤ x → (Rough p x ↔ (dPrim (dIdx p)).Coprime x)

private def dValid (p : ℕ) : Prop :=
  ∀ j ≤ 32, ∀ x : ℕ, 2^j ≤ x → dBounds p (dIdx p) j x

private theorem dAll_at {f : ℕ → Bool} {n : ℕ} (h : dAll f n = true)
    (j : ℕ) (hj : j < n) : f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [dAll,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hlt
    · exact h.1
    · exact ih h.2 hlt

private theorem dCheck_at (p : ℕ) (hp : 2 ≤ p) (hp' : p < 132) : dStep p = true := by
  have h := dAll_at dChecked (p-2) (by omega)
  rwa [Nat.sub_add_cancel hp] at h

private theorem dMono_at {i : ℕ} (hm : dAll (dMono i) 10 = true)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 10) :
    dRead dLow i a ≤ dRead dLow i b ∧ dRead dUp i b ≤ dRead dUp i a := by
  induction b,hab using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ b _ ih =>
    have h := dAll_at hm b (by omega)
    simp only [dMono,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hl,hu⟩ := ih (by omega)
    exact ⟨hl.trans h.1,h.2.trans hu⟩

private theorem dShrink {p i a b x : ℕ} (hm : dAll (dMono i) 10 = true)
    (hab : a ≤ b) (hb : b ≤ 10) (h : dBounds p i b x) : dBounds p i a x := by
  obtain ⟨hl,hu⟩ := dMono_at hm hab hb
  exact ⟨(Nat.mul_le_mul_left x hl).trans h.1,h.2.trans (Nat.mul_le_mul_left x hu)⟩

private theorem dCount_add {p : ℕ} (he : dExact p) (x : ℕ) :
    (if Nat.gcd (dPrim (dIdx p)) (x+1) == 1 then dCount p x + 1 else dCount p x) =
    dCount p (x+1) := by
  have hi : Finset.Icc 1 (x+1) = insert (x+1) (Finset.Icc 1 x) := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hx : x+1 ∉ (Finset.Icc 1 x).filter (Rough p) := by simp
  have hc := he (x+1) (by omega)
  change Rough p (x+1) ↔ Nat.gcd (dPrim (dIdx p)) (x+1) = 1 at hc
  unfold dCount
  rw [hi, Finset.filter_insert]
  simp only [beq_iff_eq,← hc]
  split <;> simp [Finset.card_insert_of_notMem hx]

private theorem dSmall_at {p : ℕ} (he : dExact p) (n x : ℕ)
    (h : dSmall (dIdx p) n x (dCount p x) = true) :
    ∀ y : ℕ, x < y → y ≤ x+n → dBounds p (dIdx p) y.log2 y := by
  induction n generalizing x with
  | zero => intro y hy hy'; omega
  | succ n ih =>
    rw [dSmall] at h
    simp only [dCount_add he,Bool.and_eq_true,decide_eq_true_eq] at h
    intro y hy hy'
    rcases Nat.eq_or_lt_of_le (show x+1 ≤ y by omega) with rfl|hlt
    · exact h.1
    · exact ih (x+1) h.2 y hlt (by omega)

private theorem dFloor (x p z : ℕ) (hp : 0 < p) (hpz : p ≤ z) (hz : z ≤ x) :
    x * (z-p) ≤ (x/p) * (p*z) := by
  have hy : x ≤ (x/p+1)*p :=
    Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hp).mp (by omega))
  have h1 := Nat.mul_le_mul_right z hy
  have h2 := Nat.mul_le_mul_left p hz
  have h3 := congrArg (x * ·) (Nat.sub_add_cancel hpz)
  nlinarith only [h1,h2,h3]

private theorem dLower (x p L l u a b : ℕ) (hp : 0 < p)
    (h : l = 0 ∨ l * p + u ≤ L * p)
    (h₁ : x * L ≤ (a+b) * 1000000000) (h₂ : b * 1000000000 ≤ x / p * u) :
    x * l ≤ a * 1000000000 := by
  rcases h with rfl|h
  · simp
  apply Nat.le_of_mul_le_mul_right _ hp
  have ha := Nat.mul_le_mul_left x h
  have hb := Nat.mul_le_mul_right p h₁
  have hc := Nat.mul_le_mul_right p h₂
  have hd := Nat.mul_le_mul_right u (Nat.div_mul_le_self x p)
  nlinarith only [ha,hb,hc,hd]

private theorem dUpper (x p z U v w a b : ℕ) (hp : 0 < p) (hpz : p ≤ z) (hz : z ≤ x)
    (h : U * (p*z) ≤ v * (p*z) + w * (z-p))
    (h₁ : (a+b) * 1000000000 ≤ x * U) (h₂ : x/p * w ≤ b * 1000000000) :
    a * 1000000000 ≤ x * v := by
  have haux : x * U ≤ x * v + x/p * w := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp (hp.trans_le hpz))
    have ha := Nat.mul_le_mul_left x h
    have hb := Nat.mul_le_mul_right w (dFloor x p z hp hpz hz)
    nlinarith only [ha,hb]
  linarith


private theorem dLarge_at (p : ℕ) (hp : p.Prime) (hv : dValid p)
    (hl : dAll (fun j => dLarge p (dIdx p) (dIdx (p+1)) (j+10)) 23 = true)
    (j : ℕ) (hj : 10 ≤ j) (hj' : j ≤ 32) (x : ℕ) (hx : 2^j ≤ x) :
    dBounds (p+1) (dIdx (p+1)) j x := by
  let a := j - dShift (dIdx p)
  have hc := dAll_at hl (j-10) (by omega)
  rw [Nat.sub_add_cancel hj] at hc
  simp only [dLarge, Bool.and_eq_true, decide_eq_true_eq] at hc
  have haz : 2^a * p ≤ 2^j := hc.1.1
  have hpz : p ≤ 2^j := (Nat.le_mul_of_pos_left p (show 0 < 2^a by positivity)).trans haz
  have hax : 2^a ≤ x/p := (Nat.le_div_iff_mul_le hp.pos).mpr (haz.trans hx)
  obtain ⟨hlx,hux⟩ := hv j hj' x hx
  obtain ⟨hla,hua⟩ := hv a ((Nat.sub_le _ _).trans hj') (x/p) hax
  have hs : dCount p x = dCount (p+1) x + dCount p (x/p) := roughsplit p x hp
  rw [hs] at hlx hux
  exact ⟨dLower _ _ _ _ _ _ _ hp.pos hc.1.2 hlx hua,
    dUpper _ _ _ _ _ _ _ _ hp.pos hpz hx hc.2 hux hla⟩

private theorem dPrime_step (p : ℕ) (hp : p.Prime) (h : dStep p = true)
    (he : dExact p) (hv : dValid p) : dExact (p+1) ∧ dValid (p+1) := by
  simp only [dStep,hp,if_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hprim,hm⟩,hl⟩,hs⟩ := h
  have he' : dExact (p+1) := by
    intro x hx
    rw [hprim, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd,
      rough_succ_iff hx hp,he x hx]
  refine ⟨he',?_⟩
  intro j hj x hx
  by_cases hj' : 10 ≤ j
  · exact dLarge_at p hp hv hl j hj' hj x hx
  by_cases hx' : 2^10 ≤ x
  · exact dShrink hm (by omega) le_rfl (dLarge_at p hp hv hl 10 le_rfl (by omega) x hx')
  · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    have hjx := (Nat.le_log2 hx0.ne').mpr hx
    have hx10 : x.log2 ≤ 10 := ((Nat.log2_lt hx0.ne').mpr (lt_of_not_ge hx')).le
    have hh : dCount (p+1) 0 = 0 := by simp [dCount]
    have hs' : dSmall (dIdx (p+1)) 1023 0 (dCount (p+1) 0) = true := by
      rw [hh]
      exact hs
    exact dShrink hm hjx hx10 (dSmall_at he' 1023 0 hs' x hx0 (by omega))

private theorem dBase : dExact 2 ∧ dValid 2 := by
  constructor
  · intro x _
    have hi : dPrim (dIdx 2) = 1 := by decide
    rw [hi]
    exact iff_of_true (fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le)
      (Nat.coprime_one_left x)
  · have h : dAll (fun j => (dRead dLow (dIdx 2) j == 1000000000) &&
        (dRead dUp (dIdx 2) j == 1000000000)) 33 = true := by decide
    intro j hj x _
    have h' := dAll_at h j (by omega)
    simp only [Bool.and_eq_true,beq_iff_eq] at h'
    have hc : (Finset.Icc 1 x).filter (Rough 2) = Finset.Icc 1 x :=
      Finset.filter_true_of_mem (fun _ _ q hq => (Nat.mem_primeFactors.mp hq).1.two_le)
    simp [dBounds,dCount,hc,Nat.card_Icc,h'.1,h'.2]

private theorem dValid_all (p : ℕ) (hp : 2 ≤ p) (hp' : p ≤ 132) :
    dExact p ∧ dValid p := by
  induction p,hp using Nat.le_induction with
  | base => exact dBase
  | succ p hp ih =>
    obtain ⟨he,hv⟩ := ih (by omega)
    have h := dCheck_at p hp (by omega)
    by_cases hpr : p.Prime
    · exact dPrime_step p hpr h he hv
    · simp only [dStep,hpr,if_false,beq_iff_eq] at h
      constructor
      · intro x hx
        rw [← h,rough_composite hpr]
        exact he x hx
      · intro j hj x hx
        have hc : dCount (p+1) x = dCount p x := by
          have hf : (Finset.Icc 1 x).filter (Rough (p+1)) =
              (Finset.Icc 1 x).filter (Rough p) := by
            ext m
            simp only [Finset.mem_filter,rough_composite hpr]
          exact congrArg Finset.card hf
        unfold dBounds
        rw [hc,← h]
        exact hv j hj x hx

theorem ru_spec (p j x : ℕ) (hx : 2^j ≤ x) :
    (((Finset.Icc 1 x).filter (Rough p)).card:ℚ) * 10^9 ≤ x * (ru p j:ℚ) := by
  have h : dCount p x * 1000000000 ≤ x * ru p j := by
    by_cases hp : p < 2
    · have hidx : dIdx (min p 132) = dIdx 2 := by
        have h : p = 0 ∨ p = 1 := by omega
        rcases h with rfl|rfl <;> decide
      have h₂ : dCount p x ≤ dCount 2 x := by
        apply Finset.card_le_card
        intro m hm
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,
          fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le⟩
      unfold ru
      rw [hidx]
      exact (Nat.mul_le_mul_right _ h₂).trans
        (dBase.2 (min j 32) (by omega) x
          ((Nat.pow_le_pow_right (by omega) (min_le_left j 32)).trans hx)).2
    · have h₁ : dCount p x ≤ dCount (min p 132) x := by
        apply Finset.card_le_card
        intro m hm
        obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨hm,fun q hq => (min_le_left p 132).trans (hr q hq)⟩
      exact (Nat.mul_le_mul_right _ h₁).trans
        ((dValid_all (min p 132) (by omega) (by omega)).2 (min j 32) (by omega) x
          ((Nat.pow_le_pow_right (by omega) (min_le_left j 32)).trans hx)).2
  norm_num
  exact_mod_cast h

end OMA.A342100

namespace OMA.A342100

def direct (p L d : ℕ) : ℕ :=
  ru p (Nat.log2 (L/d))*1000/d+1

def smallR (p L d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let v := smallR p L d n
    if n == 0 || p ≤ smallFac (n+1) then
      (v.1+1, max v.2 ((v.1+1)*1000000000000 / max L (d*(n+1)) + 1))
    else v

def falling (p a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => falling p a b k * ((b-a)*p-b*k)

def momentB (p a b H d : ℕ) : ℕ :=
  let k := min 7 (((b-a)*p-1)/b)
  let m := p^(k+1)
  if H ≠ 0 ∧ H < d*m then 0 else
    min (direct p (d*m) d)
      (ru p (Nat.log2 p) * 1000 * (b*p*mb p)^k /
      (1000000000000000^k * falling p a b k * d) + 1)

def leftCode (c : ℕ) : ℕ :=
  if c%8 = 4 then c >>> 6 else
  if c%8 = 5 then (c >>> 3) % 8 else
  if c%8 = 6 then c >>> (11+(c >>> 3)%256) else
  c >>> (23+(c >>> 3)%1048576)

def rightCode (c : ℕ) : ℕ :=
  if c%8 = 5 then c >>> 6 else
  if c%8 = 4 then (c >>> 3) % 8 else
  if c%8 = 6 then (c >>> 11) % (1 <<< ((c >>> 3)%256)) else
  (c >>> 23) % (1 <<< ((c >>> 3)%1048576))

def cost (L H : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,p,_,_,_,d,_ => direct p L d
  | n+1,p,a,b,i,d,c =>
    if c%8 = 0 then direct p L d else
    if c%8 = 1 ∧ H ≠ 0 ∧ H/d ≤ 128 then (smallR p L d (H/d)).2 else
    if c%8 = 2 ∧ i = 0 ∧ a < b then min (direct p L d) (momentB p a b H d) else
    if p < 997 then
       cost L H n (pn p) (a * geom p i) (b*p^i) 0 d (leftCode c) +
       cost L H n p a b (i+1) (d*p) (rightCode c)
    else direct p L d

end OMA.A342100

namespace OMA.A342100

private def roughN (p x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (Rough p)).card

private theorem le_roughN (p a b i x : ℕ) : PowCount p a b i x ≤ roughN p x := by
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hx,hp,-⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨hx,hp⟩

private theorem round_up (u v : ℕ) (hv : 0 < v) : u ≤ (u / v + 1) * v := by
  have ht := Nat.div_add_mod u v
  have hl := Nat.mod_lt u hv
  rw [add_mul,one_mul,mul_comm (u / v)]
  omega

theorem direct_spec (p a b i L d x : ℕ) (_hp : p.Prime) (hd : 0 < d) :
    PowCount p a b i x * 1000000000000 ≤ direct p L d * max L (d*x) := by
  let y := max (L/d) x
  have hx : x ≤ y := le_max_right _ _
  have hx' : roughN p x ≤ roughN p y := by
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hm
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu.trans hx⟩,hp⟩
  have hy : d*y ≤ max L (d*x) := by
    unfold y
    rw [mul_max_of_nonneg _ _ (by omega : 0 ≤ d)]
    exact max_le_max (Nat.mul_div_le L d) le_rfl
  by_cases hy0 : y = 0
  · have hx0 : x = 0 := by omega
    simp [hx0,PowCount]
  have hlog : 2^(L/d).log2 ≤ y := by
    by_cases h : L/d = 0
    · rw [h,Nat.log2_zero,pow_zero]
      omega
    exact (Nat.log2_self_le h).trans (le_max_left _ _)
  let r := ru p (L/d).log2
  have hr : roughN p y * 1000000000 ≤ y * r := by
    have H := ru_spec p _ y hlog
    norm_num at H
    exact_mod_cast H
  calc
    _ ≤ roughN p y * 1000000000000 :=
      Nat.mul_le_mul_right _ ((le_roughN p a b i x).trans hx')
    _ = roughN p y * 1000000000 * 1000 := by rw [mul_assoc]; rfl
    _ ≤ y * r * 1000 := Nat.mul_le_mul_right _ hr
    _ = r * 1000 * y := by ac_rfl
    _ ≤ ((r * 1000 / d + 1) * d) * y :=
      Nat.mul_le_mul_right _ (round_up _ _ hd)
    _ = direct p L d * (d*y) := by rw [mul_assoc]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hy

private theorem small_test (p n : ℕ) (hn : n+1 ≤ 128) :
    (n == 0 || p ≤ smallFac (n+1)) = true ↔ Rough p (n+1) := by
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    smallFac_spec (n+1) (by omega) hn]
  constructor
  · rintro (rfl|ha) q hq
    · simp at hq
    obtain ⟨pq,hd,-⟩ := Nat.mem_primeFactors.mp hq
    exact ha.trans (Nat.minFac_le_of_dvd pq.two_le hd)
  · intro h
    by_cases hn0 : n = 0
    · exact Or.inl hn0
    exact Or.inr (h _ (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩))

private theorem roughN_succ (p n : ℕ) :
    roughN p (n+1) = if Rough p (n+1) then roughN p n + 1 else roughN p n := by
  have h : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hn : n+1 ∉ (Finset.Icc 1 n).filter (Rough p) := by simp
  unfold roughN
  rw [h,Finset.filter_insert]
  by_cases hr : Rough p (n+1)
  · simp only [if_pos hr,Finset.card_insert_of_notMem hn]
  simp only [if_neg hr]

private theorem smallR_spec (p L d k : ℕ) (hL : 0 < L) (hk : k ≤ 128) :
    (smallR p L d k).1 = roughN p k ∧
    ∀ x ≤ k, roughN p x * 1000000000000 ≤ (smallR p L d k).2 * max L (d*x) := by
  induction k with
  | zero =>
    have he : roughN p 0 = 0 := by
      rw [roughN, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1)]
      simp
    simp [smallR,he]
  | succ k ih =>
    obtain ⟨he,hb⟩ := ih (by omega)
    rw [smallR]
    rw [if_congr (small_test p k hk) rfl rfl,roughN_succ]
    by_cases hr : Rough p (k+1)
    · rw [if_pos hr,if_pos hr,he]
      refine ⟨rfl,?_⟩
      intro x hx
      rcases eq_or_lt_of_le hx with rfl|hl
      · rw [roughN_succ,if_pos hr]
        exact (round_up _ _ (lt_of_lt_of_le hL (le_max_left _ _))).trans
          (Nat.mul_le_mul_right _ (le_max_right _ _))
      exact (hb x (by omega)).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · rw [if_neg hr,if_neg hr]
      refine ⟨he,?_⟩
      intro x hx
      rcases eq_or_lt_of_le hx with rfl|hl
      · rw [roughN_succ,if_neg hr]
        exact (hb k le_rfl).trans (Nat.mul_le_mul_left _
          (max_le_max le_rfl (Nat.mul_le_mul_left _ (Nat.le_succ k))))
      exact hb x (by omega)

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem scale_bound {c A B x d L : ℕ} (h : c*1000000000000*B ≤ A*x)
    (hB : 0 < B) (hd : 0 < d) :
    c*1000000000000 ≤ (A/(B*d)+1)*max L (d*x) := by
  apply le_of_mul_le_mul_right _ (Nat.mul_pos hB hd)
  calc
    c*1000000000000*(B*d) = c*1000000000000*B*d := by rw [mul_assoc (c*_)]
    _ ≤ A*x*d := Nat.mul_le_mul_right _ h
    _ = A*(d*x) := by ring
    _ ≤ (A/(B*d)+1)*(B*d)*max L (d*x) := by
      exact Nat.mul_le_mul (by rw [Nat.succ_mul]; exact (Nat.lt_div_mul_add (Nat.mul_pos hB hd)).le)
        (le_max_right _ _)
    _ = _ := by ring

private theorem weight_eligible {p a b m : ℕ} (ha : a < b) (hm : 1 ≤ m)
    (hr : Rough p m) (hw : b*m ≤ a*(σ 1 m)) : eligible p (1-(2*(a:ℚ)/b)/2) m := by
  have hb : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  apply eligible_of_abundant p m _ hm hr (by positivity)
  have hc : (b:ℚ)*m ≤ a*(σ 1 m:ℕ) := by exact_mod_cast hw
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hb).mpr (by linarith)

private theorem delta_lt {p a b k : ℕ} (hp : p.Prime) (ha : a < b)
    (hk : b*k < (b-a)*p) :
    ∀ j ≤ k, (j:ℚ)/p < 1-(2*(a:ℚ)/b)/2 := by
  intro j hj
  have hc : (b:ℚ)*j < (b-a:ℕ)*p := by
    exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_left b hj) hk
  rw [Nat.cast_sub ha.le] at hc
  have hb : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
  field_simp
  linarith

private theorem falling_eq {p a b k : ℕ} (hp : p.Prime) (ha : a < b)
    (hk : b*k < (b-a)*p) :
    0 < falling p a b k ∧
    (falling p a b k:ℚ) = (∏ j ∈ Finset.range k, (1-(2*(a:ℚ)/b)/2 - (j:ℚ)/p)) *
      ((b:ℚ)*p)^k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    have h : b*k < (b-a)*p := lt_of_le_of_lt (Nat.mul_le_mul_left b (Nat.le_succ k)) hk
    obtain ⟨hl,he⟩ := ih h
    rw [falling]
    refine ⟨Nat.mul_pos hl (Nat.sub_pos_of_lt h), ?_⟩
    rw [Nat.cast_mul, he, Nat.cast_sub h.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha.le,
      Finset.prod_range_succ, pow_succ]
    have hb : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
    have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
    have hu : ((b:ℚ)-a)*p - b*k = (1-2*(a:ℚ)/b/2-(k:ℚ)/p) * ((b:ℚ)*p) := by
      field_simp
    rw [hu]
    ring

private theorem moment_ratio (p a b k x : ℕ) (hp : p.Prime) (ha : a < b)
    (hk : b*k < (b-a)*p) :
    Count p a b x * 1000000000000 * (1000000000000000^k * falling p a b k) ≤
      ru p (Nat.log2 p) * 1000 * (b*p*mb p)^k * x := by
  let δ : ℚ := 1 - (2*(a:ℚ)/b)/2
  let R : ℚ := ru p (Nat.log2 p)
  let W := ∏ j ∈ Finset.range k, (δ - (j:ℚ)/p)
  have hc : Count p a b x ≤ ((Finset.Icc 1 x).filter (eligible p δ)).card := by
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hx,hr,hw⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hx,weight_eligible ha (Finset.mem_Icc.mp hx).1 hr hw⟩
  have hd := delta_lt hp ha hk
  have hw : 0 ≤ W := Finset.prod_nonneg (fun j hj =>
    (sub_pos.mpr (hd j (Finset.mem_range.mp hj).le)).le)
  have hr : ∀ y : ℕ, p ≤ y → (((Finset.Icc 1 y).filter (Rough p)).card:ℚ) ≤ y*(R/10^9) := by
    intro y hy
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (by norm_num)).mpr
      (ru_spec p (Nat.log2 p) y ((Nat.log2_self_le hp.ne_zero).trans hy))
  have hi := moment_rough p x k δ ((mb p:ℚ)/1000000000000000) (R/10^9) hp.two_le
    (mb_spec p x hp.two_le) hd (by unfold R; positivity) hr
  have hc' : (Count p a b x:ℚ) * W ≤
      (x:ℚ) * ((mb p:ℚ)/1000000000000000)^k * (R/10^9) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hw).trans hi
  have hf : (falling p a b k:ℚ) = W * ((b:ℚ)*p)^k := (falling_eq hp ha hk).2
  have hres : (Count p a b x:ℚ) * 1000000000000 * (1000000000000000^k * (falling p a b k:ℚ)) ≤
      R * 1000 * ((b:ℚ)*p*mb p)^k * x := by
    rw [hf]
    let Z : ℚ := 1000000000000 * (1000000000000000:ℚ)^k * ((b:ℚ)*p)^k
    calc
      _ = (Count p a b x:ℚ) * W * Z := by unfold Z; ring
      _ ≤ ((x:ℚ) * ((mb p:ℚ)/1000000000000000)^k * (R/10^9)) * Z :=
        mul_le_mul_of_nonneg_right hc' (by unfold Z; positivity)
      _ = _ := by
        unfold Z
        rw [div_pow, mul_pow ((b:ℚ)*p)]
        field_simp
        ring
  unfold R at hres
  exact_mod_cast hres

theorem momentB_spec (p a b L H d x : ℕ) (hp : p.Prime) (ha : a < b) (hd : 0 < d)
    (hx : H ≠ 0 → d*x ≤ H) :
    Count p a b x * 1000000000000 ≤ momentB p a b H d * max L (d*x) := by
  by_cases hc : Count p a b x = 0
  · rw [hc, zero_mul]
    exact Nat.zero_le _
  let k := min 7 (((b-a)*p-1)/b)
  have hk : b*k < (b-a)*p := by
    have hpos := Nat.mul_pos (Nat.sub_pos_of_lt ha) hp.pos
    calc
      _ ≤ b * (((b-a)*p-1)/b) := Nat.mul_le_mul_left b (min_le_right _ _)
      _ ≤ (b-a)*p-1 := Nat.mul_div_le _ _
      _ < _ := by omega
  have hm : p^(k+1) ≤ x := by
    obtain ⟨m,hm⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
    obtain ⟨hw,hr,hσ⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1,hmx⟩ := Finset.mem_Icc.mp hw
    exact (vanish p m (k+1) _ hp.two_le hm1 (weight_eligible ha hm1 hr hσ)
      (fun j hj => delta_lt hp ha hk j (Nat.le_of_lt_succ hj))).trans hmx
  have hm' := Nat.mul_le_mul_left d hm
  have hno : ¬ (H ≠ 0 ∧ H < d*p^(k+1)) :=
    fun h => (not_lt_of_ge (hm'.trans (hx h.1))) h.2
  unfold momentB
  dsimp only
  rw [if_neg hno, min_mul_of_nonneg _ _ (Nat.zero_le _)]
  apply le_min
  · have h := direct_spec p a b 0 (d*p^(k+1)) d x hp hd
    rw [max_eq_right hm', ← count_eq] at h
    exact h.trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  · have hi := moment_ratio p a b k x hp ha hk
    exact scale_bound hi (Nat.mul_pos (by positivity) (falling_eq hp ha hk).1) hd

end OMA.A342100

namespace OMA.A342100

theorem cost_spec (n L H p a b i d x c : ℕ) (hp : p.Prime) (hd : 0 < d)
    (hL : 0 < L) (hx : H ≠ 0 → d*x ≤ H) :
    PowCount p a b i x * 1000000000000 ≤ cost L H n p a b i d c * max L (d*x) := by
  induction n generalizing p a b i d x c with
  | zero => exact direct_spec p a b i L d x hp hd
  | succ n ih =>
    rw [cost]
    split
    · exact direct_spec p a b i L d x hp hd
    split
    · rename_i h
      have hx' : x ≤ H/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hx h.2.1)
      exact (Nat.mul_le_mul_right _ (le_roughN p a b i x)).trans
        ((smallR_spec p L d _ hL h.2.2).2 x hx')
    split
    · rename_i h
      obtain ⟨_,rfl,ha⟩ := h
      rw [min_mul_of_nonneg _ _ (by omega : 0 ≤ max L (d*x))]
      refine le_min (direct_spec p a b 0 L d x hp hd) ?_
      rw [← count_eq]
      exact momentB_spec p a b L H d x hp ha hd hx
    split
    · rename_i hp'
      obtain ⟨hq,hlt,hgap⟩ := pn_spec p hp hp'
      have hs := count_rec p a b i x (pn p) hp hlt hgap
      rw [sigma_pow p i hp, count_eq] at hs
      have hR : d*p*(x/p) ≤ d*x := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_div_le x p)
      refine (Nat.mul_le_mul_right _ hs).trans ?_
      rw [add_mul,add_mul]
      exact Nat.add_le_add (ih _ _ _ _ _ _ _ hq hd hx)
        ((ih p a b (i+1) (d*p) (x/p) _ hp (Nat.mul_pos hd hp.pos)
          (fun h => hR.trans (hx h))).trans (Nat.mul_le_mul_left _ (max_le_max le_rfl hR)))
    exact direct_spec p a b i L d x hp hd

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction OMA.S_oeis_a342100
open scoped ArithmeticFunction.sigma

/-- Independently checked subtrees are combined by the same prime split.
This lets the verifier reclaim the computation for each subtree separately. -/
private def Works (L H p a b i d r : ℕ) : Prop :=
  ∀ x, (H ≠ 0 → d*x ≤ H) → PowCount p a b i x * 1000000000000 ≤ r * max L (d*x)

private theorem checked {L H p a b i d r : ℕ} (n c : ℕ)
    (hp : p.Prime) (hd : 0 < d) (hL : 0 < L)
    (hc : cost L H n p a b i d c = r) : Works L H p a b i d r := by
  intro x hx
  rw [← hc]
  exact cost_spec n L H p a b i d x c hp hd hL hx

private theorem combine {L H p a b i d r : ℕ} (s t : ℕ)
    (hp : p.Prime) (hp' : p < 997)
    (hl : Works L H (pn p) (a * geom p i) (b*p^i) 0 d s)
    (hr : Works L H p a b (i+1) (d*p) t)
    (he : s + t = r) : Works L H p a b i d r := by
  intro x hx
  obtain ⟨_,hlt,hgap⟩ := pn_spec p hp hp'
  have hs := count_rec p a b i x (pn p) hp hlt hgap
  rw [sigma_pow p i hp, count_eq] at hs
  have hR : d*p*(x/p) ≤ d*x := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le x p)
  refine (Nat.mul_le_mul_right _ hs).trans ?_
  rw [← he,add_mul,add_mul]
  exact Nat.add_le_add (hl x hx)
    ((hr (x/p) (fun h => hR.trans (hx h))).trans
      (Nat.mul_le_mul_left _ (max_le_max le_rfl hR)))


private theorem from_tree (L H r k : ℕ) (hL : 0 < L) (hl : L ≤ k) (hu : H ≠ 0 → k ≤ H)
    (hw : Works L H 2 1 2 0 1 r)
    (hc : r * 100000 ≤ 24949 * 1000000000000) :
    rho k ≤ 24949/100000 := by
  have count_le : ((Finset.Icc 1 k).filter IsAbundant).card ≤ Count 2 1 2 k := by
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨hx, fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le, ?_⟩
    rw [one_mul, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold IsAbundant at ha
    omega
  have hs := hw k (by simpa using hu)
  rw [← count_eq,one_mul,max_eq_right hl] at hs
  have h : ((Finset.Icc 1 k).filter IsAbundant).card * 100000 ≤ 24949 * k := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 1000000000000)
    calc
      _ = ((Finset.Icc 1 k).filter IsAbundant).card * 1000000000000 * 100000 := by ac_rfl
      _ ≤ r * k * 100000 :=
        Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ count_le).trans hs)
      _ = r * 100000 * k := by ac_rfl
      _ ≤ 24949 * 1000000000000 * k := Nat.mul_le_mul_right _ hc
      _ = _ := by ac_rfl
  have hk : 0 < (k : ℚ) := by exact_mod_cast hL.trans_le hl
  unfold rho
  exact (div_le_div_iff₀ hk (by norm_num : (0 : ℚ) < 100000)).mpr (by exact_mod_cast h)


private theorem from_cost (L H n c k : ℕ) (hL : 0 < L) (hl : L ≤ k) (hu : H ≠ 0 → k ≤ H)
    (hc : cost L H n 2 1 2 0 1 c * 100000 ≤ 24949 * 1000000000000) :
    rho k ≤ 24949/100000 :=
  from_tree L H _ k hL hl hu (checked n c Nat.prime_two Nat.zero_lt_one hL rfl) hc

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem block0 (k : ℕ) (hl : 200705 ≤ k) (hu : 285000 ≠ 0 → k ≤ 285000) :
    rho k ≤ 24949/100000 :=
  from_cost 200705 285000 106 0x23155555555518aaaaaaaa3155555518aaaaa315555462aa8ae3bcc3a375fe462aaaaaa315555462aaaa8c55515c779872315555462aaa31554571ae462aaa311813877231530c3118138d7230c30c30c30c30c30c462a1f997088c55542088c09c478c3118623150fc53a0f000c0f462aaa3150fcaa11181395420862302714e462a1f9c72315550822302711e30c1118618618844604e1dc93aa723155508618621044604e23c93918aaa8410c3118138bf2315545737ee3c004a7c01177a3155555518aaaaa31554571de462aaa3150fcaa31555088c09c3b918687e462a1f9c723155518aaa2b8d778e462aaa3150fcaa11181395420862302714e462a1f9c72315550822302711e30c461862302714e83c8c30c30c30c30c30c30c30c30c30c30c30c124f23155518aa302711e461862302714e462a6186186186188c09ca78442088c09caa30d0fc6231188c09c3b8c742e0016be006bfd18aaaaa3155518aa3150fc53918aaa8c4604e1dc8c543f2beabc8c555462a6188c09c5f918618618621044604e23cab84462aaa1044604e23c8c343f182231530c462a6188c09c5f95764e00189e8c5555518aaa8c4604e1dc8c55515cbb918aaa8c55181388f230c3118138a7230c30c30c30c311813937088c54c11186188c543f17e55c0026bd18aaa844604e1dc8c543f2a844604e55082188c09c538c4618621118138771eea5c8c55555188410c4604e29c7b918aaa8c462a1f88f211181395462aa8ae43d23bff0010bf003fde00d0bc02dd780846f462aaaaaa315555462aa8ae3bc8c5555518aaa8c543f17e462aaa30c3118138a7230c30c30c31181390723150fd5f918aaa8c54c30c4604e35c8c30c30c30c30c31181394f230d0fc2231531088c09c3b8f70008df42230272aaa30c310820862302717e4fc8c55181395461862302714e462aa8ae7dc00217c00d8fa315555462aaa11181387723150fcaf918aaa841044604e29c8410410c4604e35c8c343f23150fd7b918aaa8411181388f230d0fc8c343f230d0fc623118138775fe462aaa11181387721041118138a7230d0fc6186082230c30c30c462a1f9077ae46186186186082082230c30c30c30c30c30c30c30c30c31082188c09c53aa77ce11186230272a8c54c30c30c31181391f230c30c30c30c30c31088c09c3b9b7082088c555462a8c09c4790821862302717e461a1f918687e10411182188c30c42230270ee3dcbb8004af80123f00677e22315555462aaa3150fc5f9188c09caa30c30c4604e2fc8c543f3be462aaa30c4604e23c8c54c30c30c30c4604e4dc8c30c30430c30c30c30c30c30c30c30c311813a6f030c30c3087231554c462a62302714e4fc0038fd18aaa8c4604e1dc8c30c4604e29c8c30c30c30c31181391f231530c30c30c30c30c31181399723050fc2082230c30c46186188c09c5f957000dff1041118aaaaa31088c09c3b8c7230c30c31186186186230271de67c8c30c30c30c30c30c30c461a1f9af230c30c30c30c30c30c30c30c30c30c30c30c3118287eb3c208208223155518a988c09c539186186188c09c6b9186186186186188c09c9b9186186186186186186186186230273be462a6186186186186186186186186188c09d1f918a9861861861861861861861861861861861861861861861862302771e10410410410410442088c09caa1041041044604e3bc8c343f230d0fc8c343f210410410410430c30c311813997082082082082082082082082088c30c30c30c30c30c30c30c30c30c30410410410410411186186186186186186186186186186186186186186186186186186186186186186186082082082088c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10410410400249e00743c011bf8030cf00957e01713c040f780d64f k (by decide) hl hu (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem block1 (k : ℕ) (hl : 285000 ≤ k) (hu : 410000 ≠ 0 → k ≤ 410000) :
    rho k ≤ 24949/100000 :=
  from_cost 285000 410000 106 0x8c555555555462aaaaaaa8c555555462aaaaaa315555462aaaa3790736e99d97918aaaaaa8c555555462aaaa8c55515c8c555546f30e8dc8c5555518aaaaa11181395462a1f8f731e462aaa311813877231530c3118138d7230c10c30c30c30c30c420822302714e7fc22315550822302711e42086188c09c5f8c1118621118138771becbc003c7d18aaaaa3155518a87e2fc8c55546230270ee42086186230271ae462a1fa5f21044604e5518687e30431186186188431181388f27eafc8c55546186188410c3118138bf2ae462aaa30c3044604e2fc8c55515cdfbbf00155f00545e8c555555462aaaa8c55515c77918aaaaa3155518a87e2fc8c55546230270ee46186186230271ae462a1fa5f23155518aaa8c543f17e4fc002a3d18aaaaa31555088c09c3b918a87e57c844604e55082188c09c53918687e462a1fa2f21044604e5518687e304461862302714e83c8c30c30c30c30c30c30c30c30c30c30c10c124f23155518aa302711e461862302714e462a618618618618844604e1dccf84462aaa111813877210c3118138a7230d0fc2231188c09c3b8c766e001c7e0083bd18aaaaaa8c555422a844604e1dc6f918aaa8c4604e1dc8c543f2beb9c8c555462a618844604e1dc879186186186210430c4604e2fcc384462aaa1044604e23c8410c3118138bf230d0fc2188c54c3118a9862302717e55c00207c007bfa315555462aaa311813877231554572ee462aaa3154604e23c8c30c4604e29c8c30c30c30c30c4604e4dc2211530c4618621118138771ee63c00287d18aaaaa31555188c09c3b918a87e57c844604e55082188c09c53918687e31186188410c4604e29c93b2f231555546230c3118138a71ee462aaa31088c09c3b8c7231555188c09c3b918aaa2b9775ce00127e00523c01217803c3f00da1e0279bd18aaaaaa8c5555518aaaa8de41c8c5555518aaa8c543f17e462aaa30c3118138a7230c30c30c311813907231554575ae462aaa31530c3118138d7230c30c30c30c30c4604e53c8c30c30c30c30c30c30c30c30c311813a0f088c54c462a62302714e49c00337d18aaa8c4604e1dcaa30c311861862302717e4fc8c55181395461862302714e462aa8ae7dc0024bc0100fa315555462aaa31181387723150fcaf918aaa8c30c4604e29c8c30c30c4604e35c8c343f23150fd7b918aaa8c31181388f231510c30c30c4604e47c8410430c30c30c4604e4dc8c343f088c4604e1dc0026bd088c09caa1041044604e2fc8c343f230d0fc8c343f186082088c30c30c31088c09c3b93f00091f462aaa111813877186186182082082088c30c30c30c30c30c30c30c30c30c461a1fa3f0008cf11186230272a8c54c30c30c3118a87e4dc8c30c30c30c30c30c42188c09c479cf082088c555462a8c09c4791861862302717e462a2186186186186188c09cbf918687e30411088c09ca986188c30c420862302714e49d1380069f80167f007e7e22315555462aaa3150fc5f9188c09caa30c30c4604e2fc8c55515cfb918aaa8c31181388f231530c30c30c311813937230c30c30c30c30430c30c30c30c30c30c462a1fa87088c555420822302714e3118a988c09c53a0f000edf462aaa311813877230c3118138a7230c30430c30c4604e47c8c54c30c30c30c30c30c4604e65c8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c4604e00125e2082231554c30c111861862302717e67c005e7c4104462aaaa8411181395462a1f90f211181395420822302714e31188c09c3ba17231554c30c30c46186186188c09c779e7230c30c30c30c30c30c11186186186186186186186186230273bed3c8c30c30c30c30c30c30c30c30c30c30c30c104061862302714ecdc208208223155518a988c09c539186186188c09c6b9186186186186188c09c9b9186186186186186186186186230273be462a6186186186186186186186186188c09d1f918a9861861861861861861861861861861861861861861861862302771e104104104104104462aaa11181387721044604e23c841044604e29c841041118138bf2104104104111813907210410410410430c4604e53c8410410410410c30c30c4604e65c8410410410430c30c30c30c4604e71c8410410410410410c30c30c30c30c4604e89c8410410410410410430c30c30c30c30c4604e95c8410410410410410430c30c30c30c30c30c311813a9f082082082082082082082082088c30c30c30c30c30c30c30c30410410410410410410411186186186186186186186186186186186186186186186186186186186186186186182082082082088c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410400249e00743c011bf804a0f00c7fe01fcfc057a781145f k (by decide) hl hu (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem block2 (k : ℕ) (hl : 410000 ≤ k) (hu : 610000 ≠ 0 → k ≤ 610000) :
    rho k ≤ 24949/100000 :=
  from_cost 410000 610000 106 0x8c555555555462aaaaaa31555554872a8c5555555518aaaaaa8c5555518aaaa8de41cdba7f7ee462aaaaaaa8c555555462aaaa8c55515c77918aaaaa315545723155551bcc3b4f231555555088c09caaa8c4604e5518a87e3dce3918aaa8c4604e1dc8c54c30c42230270ee49c8c30c30c30c30c30c3118687e65c221044604e5518687e461a1f8431186210c4604e23c7bac7000e1f462aaaa8c555462a1f8bf231555188c09c3b9186182188c09c6b918a87e97c844604e550822302711e461a1f918687e30411186186188c143f1deddc8c5555518618223050fc6b918aaa8c30c3118138bf23155518a87e2fd13bbf0016cf00567e8c555555462aaaa8c55515c77918aaaaa3155518a87e2fc8c55546230270ee46186186230271ae462a1fa5f2315555462aaa3150fc5f957000abf462aaaa8c555462a62302714e462a1f98f231555082188c09c53918687e461a1f918a87e97c844604e55082088c09c53918687e461a1f8c11186188c09c53b2f230c30c30c30c30c30c30c30c30c30c10410493c8c555462a8c09c479186188c543f17e462a2186186186188410c4604e29ce784462aaa311813877210430c3118138d723050fc6231188c09c3b8c76ce001e5e00937d18aaaaaa8c5555518aaa8410c15c8c4604e1dcbb918aaa8c4604e1dc8c55515cbbbaf23155518a98621043118138a727e46186186188c343f20e1118aaa8c31181388f230c30c4604e2fc8c343f1822115304462a618844604e1dc879a70008bf001efe8c5555518aaa8c4604e1dc844604e5518a87e3dd0b918aaa8c55181388f230c3118138a7230c30c30430c3118a87e53c2231554c10c46186210c4604e23c879d7000adf462aaaa8c55546230270ee462aa8ae5dc8c55546230270ee462a2186188c09c77918287e11186188c30c4604e29c93bdf231555542230272a2230c3118a87e2fcc7918aaa8c42188c09c478df231555188c09c3b918aaa8c55515c6b9f76fe00173e0061fc0150f8043bf00f15e02b5fd18aaaaaa8c5555518aaaaa31554571de61c8c5555518aaa8c543f17e462aaa30c3118138a7230c30c30c311813907231554575ae462aaa31530c3118138d7230c30c30c30c30c4604e53c8c30c30c30c30c30c30c30c30c311813a0f08841153118a988c09c5393f000d0f462aaa3150fcaa1118139542088c09c479188c09c3b9e7231554c30446186188c09c5f98723154604e55186188c09c53918aaa8c543f17e97c0038fc012afa315555462aaa31181387723150fcaf918aaa8c30c4604e29c8c30c10c4604e35c8c30c30c30c30c30c30c3118139af23150fc00233d18aaa8c31181388f231530c30c30c4604e47c8c30c30c30c30c4604e4dc8c143f088c4604e1dc0026bd18aa30272a8411181388f210410410c4604e3bc8c343f230d0fc8c343f230d0fc2082082230c30c30c420862302714e5bc00313d18aaa844604e1dc841044604e29c841041041118138ef230d0fc6186082082082082230c30c30c30c30c30c30c30c30c3118287e8fc0035bc446188c543f2a8c54c30c30c31082088c09c5399f230c30c30c30c30c3118687e5fc208223155518aa302711e46186188c09c5f918a986186086186186230272fe460a1f8410442230272a8431181388f186088c30c461862302714e49d6f80075780184f00983e22315555462aaa31554571ae46230272a8c30c31088c09c3b90f211181395462a1f8f75ce462aaa30c4604e23c8c54c30c30c30c4604e4dc8c30c10c30c30c30c30c30c30c30c30c31082088c09c53aef230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3000777a11181395420822302714e461a1f8c462a62302714eabc00817d18aaa8c4604e1dc8c30c4604e29c8c30c30c30c31181391f231530c30c30c30c30c311813997230c30c30c30c30c30c30c30c30c30c30c30c30c30c10c30c30c30c30c30c30c30c3118a87e0012be208221118139542082088c09c5f8c304111821862302717eafc00683c4104462aaa3150fcaa1118139542088c09c47918a87e6bc8c55542088c09c4790820822302717e461a1f918a87eb1c844604e550820822302717e42082082230271ae461a1f8c46230270eee5c841118139542082088c09c5f8c30c30446186186188c09c77b1f230c30c30c30c30c10411186186186186186186186186230273bed3c8c30c30c30c30c30c30c30c30c30c30c104104460a1facf082082088c555462a62302714e46186186230271ae461861861861862302726e46186186186186186186186188c09cef918a9861861861861861861861861862302747e462a6186182186186186186186186186186186186186186186188c09dc7841041041041041118aaa841041118138bf231510410410c4604e47c8410410410c31181391f210410410410430c311813967210410410410410c30c311813997210410410410410430c30c30c3118139f7210410410410410410410c30c30c30c30c311813a87210410410410410410410430c30c30c30c30c30c311813ae7082082082082082082082082082082088c30c30c30c30c30410410410410410410410410410411186186186186186186186186186186186186186186186186186186186186186182082082082082088c30c30c30c30c30c30c30c30c30c10c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10410410410400249e00743c011bf80461f00c01e021f7c066f781461f k (by decide) hl hu (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem block3 (k : ℕ) (hl : 610000 ≤ k) (hu : 970000 ≠ 0 → k ≤ 970000) :
    rho k ≤ 24949/100000 :=
  from_cost 610000 970000 106 0x2315555555555462aaaaaaa8c555555462aaaaa90e4dc8c5555555518aaaaaa8c5555518aaaa8de41cdba7f00094f462aaaaaa3155551bcaa3155555518aa30272a8c543f2a8c55515cd3918aaaaa315545723155551bcc3800407a315555462aa8ae5518aaaaa1118139542088c09c479188c09c3b9e7231181395462a1f8f773e462aaa31088c09c3b8c7231530c3118687e3bc8c30c30c30c30c30c3118687e65c8c30c30c30c30c30c30c30c30c30c30430c30c30c30c30c30c30c30c30c30c30c30430c30c30c30c30c30c30c30c30c30c30c30c30430006cfa30c4604e55086186186188c09c83918687e10c46188c31181388f1eee3c0077fd18aaaaa3155518a87e2fc8c55546230270ee46186186230271ae462a1fa5f23118139542086188c09c5f918687e461a1f8410446186182230c30c3118138d730e0010fe8c55555088c09caa3150fc7b9186182231530c30c30c462a1f93739e462aaa30c30c462a1f8d721044604e5518a87e43d4780063f801e1f008e3e8c555555462aaaa8c55515c77918aaaaa3155518a87e2fc8c55546230270ee46186186230271ae462aa8ae9dc8c5555518aaa8c55181388f21e462aaa3150fc5fa8f000d5f462aaaa8c555462a62302714e462a1f98f231555186188c09c5391861861861862302723e461a1f918a87ecfc8c54c4604e550861862302717e461a1f918687e1044618621118138771eef1c8c30c30c30c30c30c30c30c30c304104104124f23155518aa302711e4618621041118138a724e462a6186186186188c343f2ce1118aaa8c4604e1dc8c30c30c4604e35c8c54430c30c30c30c30c4604e65c2231555088c09c3b844623150fc479c7000b7f00287e00b37d18aaaaaa8c5555518aaa2b8ef2315555462aaa1044604e23c8c543f2ee42230272a8411181388f188c4604e1dcff918aaa8c4604e1dc8c55515cbb8005d7a315555462aaa3150fc5f908a986230c3118138a727e46186186088c54410c30c30c31181394f42e1118aaa8c31181388f230c30c4604e2fc8c143f082210431510c462a6188431181388f24e7bc00253c00a17a315555462aaa31088c09c3b8c723155518a8862302717e462a1f9a762e462aaa3154604e23c8c30c462a1f8bf230c30c30c30c31082088c09c539b708844604e550822302711e30c11186188430c4604e29c93adf000def462aaaa8c55546230270ee462aa8ae5dc8c55546230270ee462a6186188c09c7790861861861861862302729e11186088c30c462a1f8bf27e00141e8c55542230270ee462a1f9542088c09caa30d0fc6230c31088c09c3b8f748e462aaaa8c421862302714e3dc8c5554623150fc47918aaa844604e1dc8c55515cbbaaf0008cf00229e00837c01bc7805cbf01389e03bffd18aaaaaaaa3155555518aaa8c543f2a8c55515caba072315555462aaa3150fc5f918aaa8c30c4604e29c8c30c30c30c462a1f91f2315550822302711e462a1f97700081f462aaa31530c3118138d7230c30c30c30c30c4604e53c8c30c30c30c30c30c30c30c30c31088c09c3ba5f088c55542088c09c478c1118a988c09c53a0f000f4f462aaaa8c55542088c09c47918a87e5dc841118139542082188c09c5f918687e46230270eea5c844604e55082088c09c538c30446186188c09c5fa8f23154604e55186188c543f17e462aaa1044604e23c8c543f2eecbc0056fc018f7a315555462aaa31181387723150fcaf918aaa8c30c4604e29c8c30c30c4604e35c8c30c30c30c30c30c30c3118139af23150fc00233d18aaa8c31181388f231530c30c30c4604e47c8c30c30c30c30c4604e4dc8c143f088c42230270ee31c00293d18aa30272a8c31181388f230c30c30c4604e3bc8c30c30c30c30c31181394f210430c30c30c30c30c30c30c4604e77c8c143f23050fc2082082230c30c30c42082186188c09c779b700123f42230272a841041118138bf2104104104111813907230d0fc8c343f210410410410410430c311813997210410410410410430c30c30c4604e77c2082082082082082088c30c30c30c30c30c30c30c30c304460a1fa3f00158f1118621044604e23caa31530c30c30c461a1f937230c30c30c30c30c3118687e5fc208223155518aa302711e46186188c09c5f918a986186186186186230272fe46186186186186086186186186186186188c09d378410442088c09caa10410c4604e2fc8c343f082088c3044618623150fc5f93f74e00293e00783c03047888c5555518aaaaa3155518a87e2fcab9188c543f2a8c30c310820862302717e55c8411181395461a1f918a87e5dde3918aaa8c31181388f231530c30c30c310822302711e67c8c30c30c30c30c30c30c30c30c30c30c3118687ea1c8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c001dde8c555420822302714e461a1f918687e461a1f84462a22302714ed1c00863d18aaa8c4604e1dc8c30c4604e29c8c30c30c30c31181391f231530c30c30c30c30c311813997230c30c30c30c30c30c30c30c30c30430c30c30c30c30c30c30c30c30c30c30c30c310820822302717e0014be20822315550822302711e42082088c09c5f918687e461a1f8c30411186186211181387721e00117e007abc4104462aaaa8c555462a1f8bf2315550822302711e462a1f97723155518a888c09c53918a882086230271de462a20820821862302726e462a1f800407a31555088c09c3b918a882088c09c6b918687e461a1f918687e461a1f918a87effc844604e550822302711e42082082230271ae461a1f918687e461a1f918687e11188c09c3b80049fa1118139542088c09c479082082088c09c6b918687e461a1f918687e30c10411186186186230271de00143e8c55530c30c30c10410410411186186186186186186186186230273bee5c8c30c30c30c30c30c30c30c30410410410410446186186186186186186186186186186086186186186186186186186186186186186188411181388f000a2f001f5e208208223155518a988c09c539186186188c09c6b9186186186186188c09c9b9186186186186186186186186230273be462a6186186186186186186186186188c09d1f918a98618618618618618618618618618618618618618618618621044604e23dfb841041041041041118aaa8c30c3118138bf231530c30c30c4604e47c8c30c30c30c31181391f230c30c30c30c30c311813967230c30c30c30c30c30c311813997230c30c30c30c30c30c30c30c3118139f7230c30c30c30c30c30c30c30c30c30430c311813a87210410410410430c30c30c30c30c30c30c30c30c30c30c30c311813b77082082082082082082082082082082088c10410410410410410410410410410410410410410411186186186186186186186186186186186186186186186186186186186082082082082082082082088c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410400249e00743c011bf80473f00c3fe029cfc07aef81903f k (by decide) hl hu (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem block4 (k : ℕ) (hl : 970000 ≤ k) (hu : 1500000 ≠ 0 → k ≤ 1500000) :
    rho k ≤ 24949/100000 :=
  from_cost 970000 1500000 106 0x2315555555462aaaaaaa4f95462aaaaaaa8c555555462aaaaa90e4dc8c5555555518aaaaaa8c5555518aaaaa31554571de61d1baff000a4f462aaaaaaa8c555555462aaaa3791f23155555518aaaaa3155518aa302711e462a1f9772315545751e462aaaa8c55515c8c5555518aaa2b8ef40e0015be8c555555462aaaa844604e5518a87e3dc8c55515d07918aaaaa31555088c09c3b918a87e57c844604e55082188c09c53918687e46230270ee99c8c4604e5518a87e3dc002d3d18aaaaa31188c09c3b8c7231530c311861862302717e5bc8c30c30c30c30c30c3118287e65c8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10410006cfa30c4604e55186186186188c09c839186186186186186182230272fe104462aa982230c4604e23c9f80051780229f462aaaa8c555462a1f8bf231555188c09c3b9186186188c09c6b918aaa2ba7723118139546186188c09c5f91861861861861862302729e460a1f8410446186182230c30c3118a87e3bccf800567a3155518a87e5518aaa844604e1dc8410c4604e29c8c543f45e462aa986082231530c30c10c42230270ee5bd27918aaa8c30c310822302711e49c8c55542086188c09c5f918aaa2b9bf71e00257e009b7c02e2fa3155555518aaaaa3155551bc83918aaaaa3155518a87e2fc8c55546230270ee46186186230271ae462aaa3150fc5fadf2315555462aaa1041118138a723154604e23cef918aaa8c55515c6bb77000fff462aaaa8c555462a62302714e462a1f98f231555186188c09c5391860861861862302723e46186186186186186186186188c09cef918aaa2b8004f7a3153118139546186188c09c5f9186186186186186186230272fe460a1f8411186188410c4604e29c93800537a30c30c30c30c30c30c30c30410410410410493c8c555422a844604e1dc6f9186188410c30c4604e35cab918a98618618618223050fcb384462aaa311813877230c30c3118138d7231530c30c30c30c10c3118a87e6bc221044604e5518687e3118844604e1dc63a17000c4f002c1e00d6fd18aaaaaa8c5555518aaa2b8ef2315555462aaa3150fc5f9088c09caa10c4604e23c8c543f35e462aaa1043118138a7230d0fc2231181387748e462aaa311813877211181395462a1f8f742e001f7e8c555462a1f95462aaa1041118138a723150fcc7918aaa6186230c3118138a72de46186186088c54c30c30c30c31181394f42e1118aaa8c31181388f230c30c4604e2fc8c30c30c30c30c30c30c30c30c3118a87e89c208844604e550822302711e3041118a986231530c4604e2fcabb0f000f5f003a1e8c555555462aaaa8c46230270ee31c8c555462a6188c09c5f918aaa2b9bf68e462aaa3154604e23c8c30c42088c09c4790f230c30c30c30c3118687e53c223154604e550820862302717e461a1f8410446182230c3118a87e2fc9fba7000f4f462aaaa8c55546230270ee462aaa3150fc5f9df231555188c09c3b918a986186230271de46186186186186188c09ca78446086230c31088c09c3b8f72ee0014fe8c5555518aaa8c4604e1dc8c543f2be462aaa111813877230d0fc8c343f088430c420862302714e49d97918aaaaa3155444618623150fc5f95723155518844604e1dc63918aaa8c4604e1dc8c555462a1f8bf3bed3c002b3c00b0f8026ef007f1e01c6bc05e77812a0f462aaaaaaa8c5555518aaa8c543f17e5518aaaaa3155518a87e2fc8c55515cebb6f2315555462aaa3155518a87e2fc9f918aaa8c30c462a1f8bf230c30c30c310822302711e5bc8c555420822302714e461a1f918a87e7dc0027bd18aaa8c54c30c4604e35c8c30c30c30c30c31088c09c3b99f230c30c30c30c30c30c30c30c30c42082188c09c5faa7088c555420822302714e461a1f8c1118a888c09c53a8f00117f462aaaa8c555462a1f8bf231555086188c09c53918a87e63c8c55542230270ee461a1f918687e461a1f9188c09c3bacf231555082088c09c53918687e461a1f8c10446186188c543f1aecfc8c551813954618621044604e23c87918aa30272a8430c4604e29c8c543f3bef9c006bfc01e17a315555462aaa31181387723150fcaf918aaa8c10c4604e29c8c10c30c4604e35c8c30c30c30c30c30c30c3118139af231554570008ff462aaa30c4604e23c8c54c30c30c31181391f230c30c30c30c311813937230c30c30c30c30c30c30c30c30c30c30c10c30c30c30c311813b47088c46230270ee31c00417d18aa30272a8c31181388f230c30c30c4604e3bc8c30c10c30c30c31181394f230c30c30c30c30c30c30c30c4604e77c8c30c30c30c30c30c30c30c30c30c30c4604e95c8c143f082082088c30c30c31186186186230271de6dc0059bd18aaa844604e1dc841044604e29c841041118138bf21041041118138d72315104104104104311813967231510410410410410c30c3118139c7210410410410410430c30c30c3118139f7210410410410410410430c30c30c30c311813a57082082082082082082082088c30c30c30c30c30c30c30c30c304460a1fa3f001f3f1118aaaaa3155518a87e2fc8c311862302711e3dc8c54c30c30c310861861861862302723e85c8c30c30c30c30c30c461a1f97f082088c555462a8c09c4790861862302717e462a6186186186186188c09cbf9186186186186186186186186186186186211181387757e1041118aaa844604e1dc8410430c4604e35c8c343f230d0fc208223043118618844604e1dc7b97700095f002f5e0096bc03e27888c555555462aaa3150fcaa3155518a87e2fcdf9188c5444604e29caa30c30c42086186188c09c77987230c4604e55186186186230271de462a1fa27000a1f462aaa30c42230270ee37c8c54c30c30c30c461a1f94f230c30c30c30c30c30c30c30c30c30c30c461a1fa87230c30c30c30c30c30c30c30c30c30c30c30c30c30410c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c1000777a31555186188c09c539186186188c09c6b918687e460a1f84462a623150fc5fbf70022ef462aaa311813877230c3118138a7230c30c30c30c462a1f937231530c30c30c30c30c310822302711e7fc8c30410c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c461a1f8004af88208844604e550820822302717e462a20821862302720e461a1f918687e461a1f8410411186186230d0fc6b80053f80206f1041118aaaaa3155518a87e2fc8c55546188c09c47918a87e5dc8c555462a62302714e462a6186188c09c77918a986186186188c09c9b918a87e00101e8c55546230270ee462a6186230271ae42186186186188c09c8f9082186186186186186230272fe460a1f918287e462a1f80061fa31181395421862302714e420861861862302720e42082086186186186188c09cbf918287e460a1f918287e11188c09c3b800627a315550822302711e42082082230271ae461a1f918687e461a1f90820820820820861861862302735e42082082082082086186186188c09cef84460a1f8410410446186186188c09c77800937a1118139542082082230271ae420820820822302720e42082082082088c09c8f841041041041041041044608618618618618618618618844604e1dd17800797a30c30c30c30c30410410410410410410410411186186186186186186186186186186186186186082186186186186186186186186186230d0fc00263c00787882082088c555462a62302714e46186186230271ae461861861861862302726e4618618618618618618618618844604e1dd17918a98618618618618618618618618621041118138a757e462a6186186186186186186186186186186186186186186186188c343f74e104104104104104462aaa30c30c4604e2fc8c54c10430c31181391f230c10c30c30c4604e47c8c30c30c30c30c30c4604e59c8c30c30430c30c30c30c4604e65c8c30c30c30c30c30c30c30c30c4604e7dc8c30c30c30c30c30c30c30c30c30c30c30c4604ea1c8c30c30c30c30c30c30c30430c30c30c30c30c30c30c30c3044604eddc8c30c30c30c30c30c30c30c30c30c30c30430c30c30c30c30c30c30c30c30c30c4604e00119e2082082082082082082082082082088c55542088c09c479082082088c09c6b9082082082230271de42082082082088c09c8f8410410410410410410410410410410410410410410411186186186186186186186186186186186186186186186082082082082082082082082082082082088c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410410410400249e00743c0161f80594f00ea1e03483c093df81eaef k (by decide) hl hu (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece1 : Works 1500000 2500000 3 1 2 0 1 2197067719 :=
  checked 80 0x8c555555555462aaaaaaa8c555555549f2ce462aaaaaaa8c555555462aaaaa90e4dc8c5555555518aaaaaaaa3155555518aaaaa3155551bc839b74fed1c002b7d18aaaaaaaa3155555518aaaa8de47c8c555555462aaaa8c555462a8c09c47918a87e5dc8c55515d47918aaaaa3155551bc8c5555518aaa8c543f17e462aaaa379ef63e001a1e8c555555462aaaa8c55515c77918aaaaa31181395462a1f8f72315545741e462aaaa8c555462a1f8bf231555082188c09c53918a87e63c8c55542230270ee461a1f918687e461a1f9188c09c3bacf231181395462aa8ae43c0039fd18aaa844604e1dc8c543f2a844604e550820822302717e31188c09c3ba2f2315550820820de30c111861862302717e87c8c30c30c30c30c3041118287e65c8c30c30c30c30c30410410c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410006cfa30c4604e55186186186188c09c839186086186186182186230272fe10442230272a8411181388f082230c462a1f8a748e00187e00abbd18aaaaa3155518aaa2b8d7231555188c09c3b918618618844604e1dc939082230272a8c543f21edfc8c4604e551861862302717e46086186186182188c09ca7918287e10411186182088c30c30c42088c09c4793f3de0016de8c5555518aaa8c55181388f23150fcbb918aaa8431181388f230d0fc8c543f3be42230272a841041118138bf182082231530c30c30c460a1f93766e462aaaa8c30c3118287e35c8c55546186188c09c5f918aaa8c543f17e89ddf800b5f802dbf00e1de8c555555462aaaa8c5555518aaa2b8ef30e462aaaa8c555462aa8ae35c8c55546230270ee4618618621044604e23c9f9088c09caa1041118138a723150fce380044fa315555462aaa3151118138a723150fcc79088c09caa1041118138a7230d0fc8c55181388f4fe462aaa31554571ae00173e0061fd18aaaaa3155518a988c09c53918a87e63c8c555461862302714e46186186186188c09c8f9186186186186186182186186230273be42230272a8c543f1ee00165e8c54c4604e551861862302717e46186186186186186188c09cbf918287e10446182230c3118138a724e0014de8c30c30c30c30c104104104104104104104124f23155518a87e5518aaa6231181387721e462aa986088c30c30c4604e35ccf918a98618618608223050fcb384462aaa111813877230c30c3118a87e3bc8c54c30c30c30430c30c42088c09c479ff088c55542230270ee461a1f918287e11188c4604e1dc63acf000e8f00347e00ecbd18aaaaaa8c5555518aaa2b8ef2315555462aaa3150fc5f9188c09caa30c4604e23c8c543f35e462aaa30c3118138a7210c30c30c311813907088c4604e1dd87918aaa8c42230270ee31c8c555462a62302714e462a1f98f5fe00263e8c5555518aaa8c55181388f21041044604e2fc8c543f4be462aaa3151118138a7230d0fc8c343f23150fd2f918aaa841044604e29c8c343f182088c30c4604e29d53918aaa8411181388f186182082231530c30c30c30c42230270ee67db384462aaa10c4604e23c8430c3118138bf230430c30c30c30c30430c30c30c42088c09c47a7708223155518a882088c09c6b918687e1041118a982231530c462a1f8d72dee7c00447c014dfa3155555518aaaaa31554571de42230272a8c543f2a8c55542088c09c478c46230270ee71c8c555462a2188c09c5f918aaa2b9bf0009cf462aaa11542230270ee37c8c30c461a1f8bf230c30c30c30c1118287e53c223154604e551861862302717e42086186186188c09c8f8410446086230c31088c09c3b8f72ee0012fe00477d18aaaaa31555188c543f11e462aaa1041118138a723150fcc7ac7231555188c09c3b918a982186230271de46186186186186188411181388f36e1118aaa8411181388f082088c30c420862302714e49d538006d7a315555462aaa111813877231554572ee462aaa311813877210c30c3118138d723050fc2230c11186188c543f17e4fdef9088c09caa3150fcaa11181395420822302714e1118618844604e1dc7ba9723155554621043118138a71ee462aaa3118a87e23c844604e5518aaa2b90f48effc003fbc00e6780329f00a73e02573c077ff8173df (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece2 : Works 1500000 2500000 2 1 2 1 2 247067865905 :=
  checked 109 0x8c555555462aaaa3795462aaaaaa31555542230272a8c543f1ee462aaa3150fc5fa772315555462aaa3150fc5f918aaa2b9d7000a4f462aaaaaa3155518aa302711e55088c09caa3150fc7ba47231555546186230d0fc5f9186186186188c343f23e462a2230272a8c54410c30c4604e41c8c343f23150fd5f800587a3155518a98618844604e1dc939186186186186186230d0fcb39186186186186186186186186186230d0fd1384462aaa1044604e23c8c343f230d0fc2088c54c462a1f8bf5ee0022fe8c5555518aaa8c543f17e462aaa30c3118138a723150fcc7918aaa8c4604e1dc8c30c30c3118138ef23050fc8c143f23118138776fe462aaa1044604e23c8410c30c4604e35c8410410c30c31181391f230d0fc2082230c30c420822302714e4fc002b7d18aa1118138772a8c30c42086188c09c5f93f23154604e55186188c09c53918aaa2b9f70008ff00455e011cfd18aaaaa31555188c09c3b918a87e57c8c555461862302714e46186186230271ae42186186186186186186188c543f38e42230272a8c543f1ee0014de8c55546188c09c47918a9861861862302723e461861861861862302726e4618618618618618618618618618618618618618618618623150fdaf84462aaa1041118138a7188c4604e1dcef80095fa3154604e551862302711e46186186188c09c7791861861861820862302729e46186186186186186086186188c09cef9082186186186186186186182186186188c09d2b9186186186186186186186186186186186186186186186186186188c09dd38410410446186182088c30c30c1118138ef36e003a7e8c55546230270ee461862302714e46186188c09c5f9186186188c09c6b918a986186186186188c09cb3918a986186186186186186188c09ce3918a986186186186186186186186188c09d13918a882082186186186186186186186186186186188c09d73918a882082082086186186186186186186186186186186188c09da38410410410410410410411186186186186186186186186082088c30c30c30c30c30c30c30c30c30c310822302711ea9c00253c0164f888411181395462a1f95462aaa1044604e23c8c343f23150fcef9088c09caa1041118138a721041044604e2fc6188c31181388f65e4208a986186182230c30430c30c4604e47d179186186186186182088c30c30c30c30c30c30c30c4604e71d8384104462aaa3154604e23c8c30c3118138bf231530c30c30c30c30c42230270ee73c8c30c30c30c30c30c30c30c30c30c30c3118687ea1c2082231555188c09c3b9186186188c09c6b918287e460a1f84104462aaa1044604e23c6082230c31082188c09c5392754e00177e0068fc019cf80a23f1118aaaaa31554572a8c5555518aaa8c543f17e462aaa1041118138a7230d0fc8c543f3ee462aaa3150fc5f80045fa31555542230272a8c543f1ee42088c09caa1041044604e2fc623153118138a74ee462aaa1044604e23c6186188c30c30c3118138ef50e46188c09caa30c30c30c4604e3bc8c543f44e0024be844604e55088c09c3b9546188c5443118138bf24e462a6186186186210410c30c30c31181393748e46186186186186186186186186186186088c143f50e46186082082186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186182082000eef462aaa30c3118138a7230c30c3118138d7230c30c30c30c10c30c30c4604e6bc8c143f088c54c462a22302714e49c002e7c015afa31555188c09c3b918618844604e1dc7b9186186186186230d0fc9b918a986186186186186188c343f35e4618618618618618618618618618618618618618618618618618618618618618618623050fc00257c410446230272a8c30c3118138bf231530c30c311813907230c30c30c30c3044604e53c8c143f23050fc2082088c30c111861862302717e55c00367c011c7882088c5555518aaa8c543f17e462aaa10c4604e23c8c543f2ee462aaa3151118138a7231530c30c4604e3bc8c54c30430c30c4604e4dc8c543f00080f462aaa311813877231530c3118138d7230c30c30c30c4604e47c8c30c30c30c30c30c31181397f230c30c30c30c30430c30c30c3118139f7231530c30c30c30c30c30c30c30c30c30c30c30c311813ae723150fc0053fd188c09caa30c3118138a7230c30c30c311813907230c30c30c30c10c30c4604e5fc8c54c30c30c30c30c30430c30c30c4604e89c8c30c30c30c30c30c30c30c30c30c30c30c4604ea1c8c143f088c4604e1dc0052bd18aaa8431181388f210430c3118138d7210430c30c30c311813937210c30c30c30c30c4604e53c8410410c30c30c30c30c30c4604e71c208223050fc2082082230c30c30c462a1f90700125f462aaa1041044604e2fc841041041118138ef21041041041044604e47c8410410410410411181394f210410410410410411181396721041041041041041041044604e6bc8410410410410410410410c30c311813a0f082082082082082082082088c30c30c30c30c30c30c30c3118687e7dc0071fd082082082082082082082082082082082082088c30c30c30c30c30c30c30c30430c30c30c30c30c30c30c30c30c30c30c30c30c30c3118687e00131e003c3c4104104462aaa3153118138a7230c30c3118a87e3bc8c30c30c30c30c42082088c09c5f9cf230c30c30c30c30c30c30c30c461a1f9f7231530c30c30c30c30c30c30c30c30c461a1fa57231530c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c460a1fba70820820820820822315551861862302717e462a6186186188c09c8f91861861861822302723e46186186186182086230272ce461861861861860861862302732e46186186186186186186186186230273ee461861861861861861861860821861861862302750e46186186186186186186186186186186182086186186186186230276ee46186086186186186186186186186186186186186186186186186186186186186230270008cf462a618618618618618618618618618618618618208618618618618618618618618618618618618618608618618618618618618618623027000e0f461861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861860821861861861861861861861862302700104f104104104104104104104104104462aaa1044604e23c841044604e29c841041044604e35c841041041118138ef21041041041044604e47c8410410410410410411181397f21041041041041041041044604e6bc841041041041041041041041118139df2104104104104104104104104104111813a27210410410410410410410410410410c4604e8fc8410410410410410410410410410410410c30c311813acf210410410410410410410410410410410410c30c30c4604ebfc8410410410410410410410410410410410c30c30c30c311813b2f082082082082082082082082082082082082082082082230c30c30c30c30c30c30c30c30c104104104104104104104104104104104104104104104104104111861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861860820820820820820820820820820820800493c00e8780554f01437e02f67c09c7f81a91f (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece3 : Works 1500000 2500000 2 1 2 0 1 249264933624 :=
  combine 2197067719 247067865905 (by decide) (by decide) piece1 piece2 (by decide)

private theorem block5 (k : ℕ) (hl : 1500000 ≤ k) (hu : 2500000 ≠ 0 → k ≤ 2500000) :
    rho k ≤ 24949/100000 :=
  from_tree 1500000 2500000 249264933624 k (by decide) hl hu piece3 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece4 : Works 2500000 4200000 3 1 2 0 1 2241974438 :=
  checked 80 0x23155555555518aaaaaaaa31555555527cb3918aaaaaaaa3155555508aaaaa1155551bc839b721155555508aaaaa1155551bc83918aaaaaaaa3155555518aaaaa3155551bc839b74fe00117e0039bd18aaaaaaaa3155555518aaaa8de47c8c555555462aaaa8c555462a8c09c47918a87e5dc8455515d47908aaaaa1155508aa3150fc539272315555462aaa3150fc5f918aaaa8de7bdeb80073fa3155555518aaaaa31554571de462aaaa8c4604e5518a87e3dc8c55515d07918aaaaa3155518a87e2fc8c555461822302714e462a1f98f231555188c09c3b9186186186230271de460a1f918287e46230270eedfc8c4204e5508aa3150fc5395f00107f422aaa1041154204e2fc84550820820de461a1f918687e462a1fa0f210455082082b8c461a1f918687e11188c09c3ba772115420820ae420820837918687e30410446186088c09c5fb07230c30c30c30c1041044618618618618618618618618618621040fd1fb97230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304104104104001b3e8c31181395460821861862302720e461861821861861861884103f32e104420822a8c343f230d0fc2088c310822302711e3dd4780067f80360f462aaaa8c5554208aa3150fc5f93f231555188409c3b9186186188c343f1de422a8410415c8c343f23150fcc7bc721118139546086188c09c5f91861861861861862302729e462a61861861861861861861861861861861860821861861861862102774e1041108aa1041057186082088430c30c460a1f8ef49e0025fe8c5555518aaa8c55181388f23150fcbb918aaa8c31181388f230c30c30430c4604e47c8c543f57e4208a988c343f230d0fc2082088c54c30c30c1118287e4dd7f908aaa845518a87e29c8c3041118287e35c8c55542186188409c5f9088c09caa3150fc7ba5f00095f00349e00e8fc04547a1155555508aaaaa315555462aa8ae3bcc3918aaaaa1155508aa3150fc539272315551884103f11e46186186230d0fc77908aa1044604e23c8c343f23150fce3800417a315555462aaa3153118138a723150fcc7908aa311813877210430c4604e2fc8c143f23154604e23d73908aaa845518a87e29c93800687801a1f462aaaa8c555462a62302714e422a1f98f231555186188c09c5390861861861862102723e46186186082186186186186188410415d07908aa1041057230d0fc8c543f31e00197e8c54c4604e550821862302717e46186186086186186188c09cbf918618618618618618618608218618618618618618608618618618618621040fc00203c41108208a982088c30c4604e29cc380098fa11542081f9082082b84104104104104104104104104104104104136721155508aa1040fc841041118138bf23150fcfb908aa1041057230d0fc621118138773be422a84104106f230d0fc6082230c30c3118138d750e462a6186182082088c30c30c30c30c30c30c42081f9af5ae1118aaa8c4604e1dc8c30c30c42088c09c4793f231530430c30c30c30c1118687e6bc2231555188c09c3b9186186088c09c6b918287e110822a2231081387721eebc00413c012c78052ef462aaaaaa315555462aa8ae3bc8c5555518aaa8c543f17e46230272a8c31181388f23150fcd7918aaa8430c4604e29c8c30c30c30c4604e41c223108207e23d93908aaa8c42188c09c478df23155518a988c09c53908a87e63d8b8009bfa315555462aaa3154604e23c8430c3118138bf23150fd2f918aaa8c54c4604e29c8410c30c30c4604e41c8c143f23150fd9390822a8410415c841041044604e35c8c343f230d0fc2082230c3108138a777e422a8410415c8410410421c8c343f230d0fc2082082088c54c10c30c30c3118287e59c0022fc4462aaa30c4604e23c8c30c3108207e35c8c30c30410c30c30c30c30c30c3118687e89c2088c555462a6186230271ae42086186186188c09c8f84104420822a2088c54c31088c09c3b90f3ae00139e004e7c01927a3155555518aaaaa31554571de422aaa1154204e23c8455082082b918687e462a1f98f210455082088c09c53918687e11188c09c3ba4723155518a9862302717e4208aa3150fc5fa27000f0f422a8409caa11531188c09c3b8f7230c11186186188c09c6b957230c30c30c3041118287e53c223154604e551821862302717e46186186186188c09c8f84104422a8410415c2082230c31082188c09c539274ae00167e00567d08aaaaa1155518844604e1dc63918aaa8430c4604e29c84543f31ebfc8c55546230270ee462a6186188410415c8f918218618618618223050fcb3844208aa1041118138a7230d0fc2082230c11186188409c5392764e001cde8c5555518aaa8c4604e1dc8c55515cbb918aaa8c4604e1dc8c30c30c4604e35c8c54c30c30430c30c31181397f088c1044618621118138771ee5dc002abd08aaa8455188c09c3b918a87e51c845508207e461a1f918287e11182188c143f17e9dc8c5555508a888c30c4204e29c93918aaa8c42230270ee31c8455188c09c3b918aaa2b95f59e0012de004bbc0118f803a1f00c83e02bcfc0916781c1bf (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece5 : Works 2500000 4200000 2 1 2 1 2 247137807700 :=
  checked 109 0x21155555508aaaaa1155518aaa2b8d723155551bd03908aaaaa1155518aaa2b8d721155508208aa3150fc6b908a988c343f23150fc93918aaa8c543f17ee3c8c5555518aaa8c543f17e422aa8ae75c00393d08aaaaa1155518aaa2b8d72115550822a841044604e29c8c55181388f3be46230272a8c543f1eedfc845508207e462a1f9546186210c30c4604e2fc9f9186186186088430c30c30431181391f3fe462a6230272a8c54c30c30c4604e41c8c30c30c10c30c4604e4dc8c543f76e00225e841155518a986188410410c4604e35cc3918618618618618623050fcb3918618618618618618618618618223050fd1384462aaa30c4604e23c8c54c30c30c10c4604e4dc8c143f0822315310822302711e43c0021fc00aafa315555462aaa3150fc5f918aaa8c30c4604e29c8c543f31e462aaa311813877230c10c30c4604e3bc8c30c30c30c30c30c30c30c3118139df23050fc8c42081f88f000a6f462aaa30c4604e23c8c30c3044604e35c8c30c30c30c31181391f23050fc2082230c30442086188c09c5f957000b0f422aaa10455082082b9188c09c3b977211530c111861862302717e5bc8c55181395461862302714e422a8c543f14e91c002ffc014d7805c7f462aaaa8c55546230270ee422a1f95f231555186188c09c539186186188c09c6b918618618618618618618621041044604e2fd2390822a8410415c8c343f23150fcd3800667a315551862302711e462a6186186188c09c8f9186186186186188409c9b9186182082186186186186186186186186186186186186188c343f6be1108aa1041041bc8c343f230d0fc223118138774be00277e8c5518139546188c09c479186186186230271de42186186186186188c09ca79182082186186186186186186230273be46186182082186186186186186186186230274ae461861861861861861861861821861861861861861861861861862302774e1041041108aa1041057186182082088c30c30c3108138ef4fe003d9e8c55546230270ee460822302714e46086188c09c5f9086186188c09c6b918a986086186186188c09cb3918a986186086186186186188c09ce3918a986186182086186186186186188c09d13918a986186186186186082186186186186186186188c09d73918a986186186186186186086186186186186186186182088c09da3918a986186186186186186186186186186182086186186186186186186182086188c09c00233c410410410410410410446186186186186186186082082082230c30c30c30c30c30430c30c30c304460a1fa570008af006a9e221155508aa1040fc8409c7b908aa104105721041041087230d0fc8c543f47e4208aa1041041087230d0fc8c343f230d0fc8c543f54e4208aa1041041bc6230d0fc8c343f230d0fc2088c31181388f64e420822a8410410421c6186182082088c30c30c30c31181391f64e420822a6186182082082082230c30c30c30c10430c30c3108139c76ce1041118aaa8c55181388f230c30c420820ae3bc8c54c30c30c30c30c3118687e65c8c30c30c30c30c30c30c30c30c30c30c3118687ea1c2082231555188c09c3b9086186188c09c6b9186186186186186186188c09ccb918287e104110822a841044604e29c8c343f082088c304461862102714e49d938007b7801ddf0081be02f47c4422aaaa84555422a1f8bf2115550822a8c543f17e462aa8ae6fc845554208aa3150fc5f908aa1041057230d0fc8c543f31e422a8410415c84104106f230d0fc8c343f230d0fc8c543f5ee462aaa3150fc5f8006ffa1155508aa1041057188c543f27e4208aa1041057188c343f23150fcdf90822a8410410421c6230d0fc8c343f088c54c4604e29d6b908208aa1041041087230d0fc8c343f182082230c30c30c4604e3bdb39186230272a8c30c30c3118138ef23150fd13800c87a1155508aa102711e4208aa1041041bc8409c9f90822a84104106f188c343f231181387741e420822a8410410421c6186231530c4604e2fd27908a986186182088c30c30c30c30c4604e4dd23918618618618618618618618618608208223050fd43918618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618608208208208003bbd18aaa8c30c4604e29c8c30c3044604e35c8c10c30c30c30c30c10c3118139af23050fc2210454c462a62302714e4fc002f3c01a57a1154204e5508a9884103f17e4618621041118138a724e46186186186188c343f26e462a618618618618618223050fcd79186186186186186186186186186186186186186186186186186186186186186082088c143f00095f10411088c09caa30430c4604e2fc8c54430c30c4604e41c8c30c10c30c30c31181394f230c30c30c30c30c10c30c30c30c30c10c4604e9bc8c143f082082230c10446186188c09c5f9570011ff0052fe20822315555462aaa3150fc5f918aaa8c31181388f23150fcbb918aaa8c54c4604e29c8c54c30c1118138ef231530c30c30431181393723150fc00203d18aaa8c4604e1dc8c54c30c4604e35c8c30c30c30c11181391f230c30c30c30c30c30c4604e5fc8c30c30c30c30c30c30410c30c4604e7dc8c54c30c30c10c30c30c30c30c30c30430c30c30c4604eb9c8c543f0014ff46230272a8c30c4604e29c8c30c30c30c4604e41c8c30c30c30c30c30c11181397f231530c30c30c30c30c30c30410c311813a27230c30c10430c30c30c30c30c30c10c30c311813a87230c30c30c30c30c30c30c30c30c30c10c30c30c30c30c30c30c10430c30c30c4604e00113e22311813877001d2f462aaa30c4604e23c8c30c3044604e35c8c30c30c30430c4604e4dc8c30c30c30c30c31181394f230c30c30c30c10430c30c3118139c7230c30c30c30c30c30410c30c30c30c30c4604e9bc8c54c30c30c30c30c30c30c10c30c30c30c30c30c311813aff088c143f082082088c30c30c3118687e41c0075fd08aa1040fc8410410421c841041041042dc8410410410410439c841041041041041044604e59c8410410410410410410410430c311813a0f210410410410410410410410410410c30c30c4604ea7c8410410410410410410410410410410c30c30c311813acf082082082082082082082082082088c30c30c30c30c30c30c30c3118287e7dc0085bd08aa1041041bc8410410421c8410410410410cf2104104104104104111721041041041041041044bc84104104104104104104115f210410410410410410410410463c2082082082082082082082082082082082082230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c104460a1f8004c7801f9f1041041108aaa8c54c420820ae35c8c30c30c42082082088c09c7799f230c30c30c30c310820820821861862302729e97c8c30c30c30c30c30c30c30c1118287e7dc8c54c30c30c30c30c30c30c30c3041118287e95c8c54c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041118287ee9c2082082082082088c55546186188c09c5f918a9861861862302723e46186186186188c09c8f9186186186186186188c09cb39186186186186186186188c09ccb9186186186186186186186186188c09cfb9086186186186186186186186186186186188c09d439186186182082086186186186186186186186186186186186188c09dbb9186186186186186186082082086186186186186186186186186186186186186188c09c00233d18a986186186186186186186186186186186186186186186186186082086186186186186186186186186186186186186186186186188c09c00383d186082186186186186186186186186186186186186186186186186186186186186182082082186186186186186186186186186186186186186186186186188c09c00413c4104104104104104104104104110822a8410410421c841041041042dc8410410410410410ff21041041041041041044bc8410410410410410410451c841041041041041041041045dc8410410410410410410410410411bf2104104104104104104104104104104120721041041041041041041041041041041044604e9bc84104104104104104104104104104104104111813a9f2104104104104104104104104104104104104311813ab7210410410410410410410410410410410410410430c30c4604ecbc8410410410410410410410410410410410410410c30c30c4604ed1c8410410410410410410410410410410410410410410c30c30c30c4604ee9c8410410410410410410410410410410410410410410410c30c30c30c311813bef210410410410410410410410410410410410410410410430c30c30c30c30c3118138004378820820820820820820820820820820820820820820820820820822104104104104104104104104104104104104104104104104104104104104104104104104104104111861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861860820820820820820820820820820820820820820820820800493c00e8780729f017e1e03773c0c12782120f (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece6 : Works 2500000 4200000 2 1 2 0 1 249379782138 :=
  combine 2241974438 247137807700 (by decide) (by decide) piece4 piece5 (by decide)

private theorem block6 (k : ℕ) (hl : 2500000 ≤ k) (hu : 4200000 ≠ 0 → k ≤ 4200000) :
    rho k ≤ 24949/100000 :=
  from_tree 2500000 4200000 249379782138 k (by decide) hl hu piece6 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece7 : Works 4200000 7500000 3 1 2 0 1 2279549530 :=
  checked 80 0x8c555555555462aaaaaaa84555555549f2ce462aaaaaaa84555555422aaaa8c55515c84555546f30e8dc84555555422aaaa84555462a1f8bf23155551bcf7918aaaaaaaa3155555518aaaaa1155518aaa2b8d72de87d738005af80120f462aaaaaaa8c555555422aaaa3791f23155555518aaaaa3155518aa302711e422a1f97721155518a87e2fd7b908aaaaa10455181395462a8c543f14e63c8c5555518aaa8c543f17e462aaaa379ef00087f0020fe8c555555462aaaa8c55515c77918aaaaa31181395462a1f8f72115545741e462aaaa8c555462a1f8bf231555186188c09c53918a87e63c8c55546230270ee46182186188c09c779186186186186186186186182230273be460a1f91884103f11e0014de8c420820ae5508218aa3150fc6b9bf00150f462aaa30c3154604e2fc845508207e4218618379082086186188c09c83918287e462a1fb3f211542081f908208218439082082186185b841118287e11188c09c3bb87211542081f908208208213e30c10410410442186188c09c5fb17211542081f90820820de30c3041041041041044618618618618208618618618618608f7800477a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c104104104104104104001b3e8c311813954618618618621040fc8f918618618618618618608a3841108aa10c30c1bc223050fc2088c111862302711e3dd5380065f803c8f422aaaa845554208aa102714e422a84303f23150fc87a5f21155508a988410415c6b918618608213e462a8c30c15c8c143f23150fcc7bd723118139546186188c09c5f91861861861861862102729e462a618618618618618618618208218618618618618618618618619b7841044208aa1041057186182082082230c3041118287e3bd578009a7a315555462aaa3154604e23c8c543f2ee462aaa30c4604e23c8c30430c30411181391f21150fd5f90862a8430c30c309f210410c30c30c4604e47c8c143f082082231530c30c10410e700087f422a8409caa11542081f84462a1f92721153041044618618618221040fc8f9e72315551861860843908aa3050fc84543f21e8fc00337c0105780434f013d5e8c555555422aaa3150fcaa315555462aa8ae3bcf7908aaa84543f2a84555422a84103f210271ee462a8c543f14e91c8455081395422a6230c0fc5f9186182088430c30c1118138ef33e462a8c31181388f23050fc8c543f38e00151e8c5555518aaa8c54c4604e29c8c543f31e462a8c4604e1dc8c30c3118138bf23050fc8c55081388f5ce422aaa11542081f8a72315422a1f8a73ee001d5e0084bd08aaaaa3155518a9884103f17e422a8410415c8c09c87a77231555186188409c5391861861861861873918618618618618618618618608d3908aa1040fc608223150fcab800587a3153118139546186188c09c5f9186186186186186186210272fe4618618618618618618618618608208208618618618618618618618618676e104422a84104106f186082088c10c4204e29d0f8009a7a10455082082b908208208213e4208208208208679082082082082082088b908208208208208208225e4208208208208208208208208234e420820820820820820820820820863ae4208208208208208208208208218618f7841041041041041041041041041041041041000d57a1154604e550822a8430c15c223150fcab908aa1041043087210410430c27c8c143f088c4604e1dd6b90822a84104106f186088c143f082088c30c30c4204e35d73908aa1041041bc6182082082082230c30c30c10c30c30c10457d9b84462aaa31082082b8a7230c30c30427c8c54c30c30c30c30c104460a1f9af088c55546230270ee46186186230271ae1044208221108607e23c87b5f000ecf004dbe01a33d18aaaaaa8c5555508aaa84543f17e55c8c5555518aaa8c543f17e46230272a8431181388f21150fcd7918aaa8c3044604e29c8c30c30430c4604e41c2210454446181f8d76de422aaa115420820ae4604e43c8411530446088c09c4793f23155518a988c09c53918a87e63c00257c00bcfa315555462aaa3154604e23c8c30c3118138bf23150fd2f918aaa8c5444604e29c8c30c30430c4604e41c8c143f23150fd9391862a8c30c15c8c30c30c4604e35c223050fc2082230c3041bd9b90822a84104106f182082082082082088c54c30c30c30c1118287e59dc384462aaa30c420820ae2fc8c30c30421c8c30c30c30c30c30c30c30c3041118287e89c2088c555462a2186230271ae46186186186188c09c8f841044208aa1041057082088c54c1118287e35d0f80052f8013ef005efe8c555555462aaaa8c55515c77908aaa8c55181388f2115421860ae42086186230271ae462a1fa272115420860ae10411188c09c3b9a723155518a98621040fc6b908a888c543f17e8fc003cbd08aaa845508207e31181390f2115420820ae30446230270ee63c84550820820de30410446086186230271ae8dc8c30c30c104104461861861821861860861884103f38eb5c223154604e551861862302717e46186186086188c09c8f84104420822a6082082230411186188409c5392746e0015fe0074bd08aaaaa1155518a87e2fc841154604e5508aa1041057088c4604e1dcbb918aaa8c30c4604e29c84543f31e00105e8c5554621040fc47918a986186085b918618618618608223050fcb384420862a8410430c3118138ef0820822304110861884303f17e4fda780070fa315555462aaa31081387721151118a87e2fcef918aaa8c4604e1dc8c30c10c4604e35c8c54c30c30c30430c30451c22115420820ae10411182088c143f17e7bc002cbd18aaa8c55188c09c3b908a87e51c845518607e42086186230271ae460a1f8446182230c3108138a724eddc84115462a1f954208a882230c3108207e2fcb7908aaa8c460a1f88f231542210270ee4221150fc4799759e00159e00593c013e78042df00e91e03073c0a98f82082f (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece8 : Works 4200000 7500000 3 3 4 0 2 90903018833 :=
  checked 95 0x21155555508aaaaa31554571de462aaaa8c555462aa8ae35c8c555546f40e462aaaa8c555462aa8ae35c8c555461862a8c543f1ae422a8430c306f088c543f2ae462aaa3150fc5fbbf2315555462aaa1150fc5f908aaa8c543f17e8fc003dfd08aaaaa1155508aa10410572302721e462aa8ae83c84555422a8409c47908aa1041041bc62302727e420822a618223154604e23cb79188c09caa3150fc7b80052fa1155508aa1041041bc8409c9390822a84104106f18223150fcc390822a8410415c8410410421c6082230430c4604e2fd5b908a986182082088c30c10c30c11181391f45e462a6230272a8c54c30c3044604e41c8c30c30c30c10c4604e4dc84543f76e0031be841154204e5508208a9884303f1de4208aa1041057186088c30c30c4604e35d0f918618618618208223050fcb3918618618618618618618208208223050fd1384462aaa30c4604e23c8c54430c30c30c4604e4dc8c143f0822115420820ae111862302711e63c0025fc00d2fa315555462aaa3150fc5f918aaa8410c4604e29c8c543f31e462aaa311813877230c30c10c4604e3bc8c10c30c30c30c30410c30c3118139df08841153118607e35c00297d18aaa8c31181388f230c30c3118138d7230c30c30c3044604e47c8c30c30c30c30c30c10430c30c30c30c10430c4604eadc2082230c10446186188c09c5f957000fff422a8409caa1153118138a7210411510442230270ee4fc845508207e30410446186188c09c5f9ef23154604e55086188409c5390822a223150fc6ba77000f2f00637e01ddbd08aaaaa115551884103f11e422a8410415c8c09c87a47231555186188410415c6b918618618613e461861861861861861861822ee422a8410410c21c223050fc8c543f3ae0016fe8c55546188c09c47918a98618618621041041bcb391861861861861861fe46186186186186186186186186186186186186186186182098784422a8410415c8410410421c223050fc8c143f08844604e1dd87800a4fa3154604e551862302711e46186186188c09c7791861861861861862302729e46186186186186186186186188c09cef9186186186186186186186186186186188c09d2b90820820861861861861861861861861861861861861861861861884103f77e1041041108208aa1041041087186082082082082230c30c30c10b75de003fbe8c55546230270ee461862302714e46186188c09c5f9186186188c09c6b918a986186182082088c09cb3918a986186186082082086188c09ce3918a986186186186182082186186188c09d13918a986186186186186186186182086186186186188c09d73918a986186186186186186186186182086186186186186188c09da3918a882082086186186186186186186186186186186082082186186186186186188c09c00233d18618618618618618618618618618618618618618608208618618618618618618618618618618618618608208218618618618618618618623027000e9f10410410410410410446186186186182082082082082082230c30c10430c30c30c30c30c30c104460a1fa570008af0088de223155518aa30c0fc8c09c7b918aa30c3057230c30c3087210c30c30c30c4604e47c8c543f63e4618aa30c30c3087210c30c30c4604e3bc8410430c30c30c30c4604e59c8c143f23150fc0023fd08aa1041041bc8410410421c8410410430c30cf082082082230c4604e23de390822a84104106f210410410410433c6182082082082082088430c30c30c31081391f00089f4208aa1041041087210410410410433c6182082082082082082088c30410c30c30c30c30c30c318f000a0f1041108aaa845508207e29c8c30c30c21c8c54c30c30c30c30c10451c8c30c30c30c30c30c30c30c30c30c3041118287ea1c2082231555188c09c3b9186186188c09c6b9186186186182086186188c09ccb918618618608618618618618608218618618621040fd5b84104422a84103f1820820822304110861884103f17e4fd4f8009a780207f00a1be037abc4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece9 : Works 4200000 7500000 2 1 2 2 4 156268487345 :=
  checked 108 0x2315555462aaa3150fc5f918aaa8c315462a1f8bf2315545737e462aaa30c5518a87e2fc8c55186182b9086186186230271de462a1fa3f210c550821860de42086186184f9082082186186188c09c9b84460a1f918a87effc8c555462a1f8bf00116f422a8c09caa115421860ae4218618610e462a1f9d7211542181f90861860de4208618618616e1118a87ea7c8455082082b9082082082185b84104460a1f84462a22302714ecdc84115420820ae4208208210e4208208208216e30c10410410411182086186230271de00115e8c3118139542086186188c09c77908aa102711e9dc0080fd08aa10272a84550820820de4204e49c841154208208210e31181396f211542081f908208208438c30c4604e7bc84550820820de4208208210e30c10411188c09c3ba9f21041154208208210e30c3041041118a9862302717eabc8455082082b90820820de42082082084f8c304104104104461861861821862302726e00115e8c30c30c30c30c30c30c304104104104111861861861861861861820861861861861861860861861861862102771e00175e8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c104104104104104104001dde8c555421862302714e42186186230271ae46186182082186186186188c09cd7841108a982088c5444604e29cab8005af8047ff422aaa104550820820de4204e4fc8455082082b908208208213e3118139ef210455082082b908208208213e30c46181fa372115420820837908208208438c30411186188c09c53ab7211542081f8c30c304104111861861860861862302729eb7c8c54c30c30c304104104461861861860861861862302732ec1c8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304104104104460a1f8004af882088c4604e551861822302717e462a61860862302720e46186186182186188c09ca79082186186186186186186082186186186230274de461861861861861820861861861861861861820821861861861862302774e104104422a84104106f182082088c3043108138bf46e00351e0111fc4104462aaaa8c555462a1f8bf2315551862302711e462a1f97723155518a988c09c53918a986186230271de462a61861861862302726e462a1f800407a31555188c09c3b918a986188c09c6b90821861861862302723e46082186186186186188c09cbf9186182082086186186186186188c09cfb918a986186186182082082186186186186186186188c09d73908a87e0029fe844604e55082188c09c539082186186188c09c839186182086186186186230272fe462a61861820821861861861861862302744e461861861860820820861861861861861862302750e46082082086186186186186186186186186182082186186186186186186186188c09c00227c44621040fc47800eafa315551862302711e46186186230271ae461861861861862302726e46186186186182088c09ca79186186186186186182082188c09ce39086186186186186186186186082186186230274de462a2082186186186186186186186186082186186188c09d7f91861861861861861861861820861861861861861861861861860820821861861861862302700095f460a1f8410410446186186088410430c3118138ef36e00517e8c5518607e4618618610e4618618618616e461861861861861ce46186186186186186230272ce46186186186186186186186186188c09d0790821861861861861861861861861861861862302753e42082186186186186186186186186186186086188c09d679082082082186186186186186186186186186186182086186230276be42082082082086186186186186186186186186186186182086186188c09ddf8410410410410410410410410446186186186186186186082088c143f3ee005fde8455082082b90820820843908208208213e420820820820821ce4208208208208208208208af908208208208208208208208bb908208208208208208208208208237e420820820820820820820820820823ae4208208208208208208208208208208240e4208208208208208208208208208208208246e4208208208208208208208208208208208208208252e4208208208208208208208208208208208208208219579082082082082082082082082082082082082082082186197b841041041041041041041041041041041041041041041118618618618618618618618618618618618618618618618618618618618618208208223050fc00263c01f8f8820820884550813954208aa1041041bc8409c9f908aa1040fc84104106f210410410427c8409d2b90822a84104106f210410410410b71862302749e422a84103f21041041bc8410410410410cf186088c30c15d7f90822a8410410421c8410410410410cf186082088c30c30c3118138ef71e4208a986182082082088c30c30c30c30431181394f54e46186186186082082082082088c30c30c30c30c30c10c30c3118139df72e462a6186186186182082082082082088c30c30c30c30c30c30c10c30c30c30c4604e95c00237d18a98618618618618618618618618618208208208208208208223050fdd3841041041041041118aaa8c30c3118138bf231530c30c30c4604e47c8c30c30c30c31181391f230c30c30c30c30c311813967230c30c30c30c30c30c311813997230c30c30c30c30c30c30c30c3118139f7230c30c30c30c30c30c30c30c30c30c30c311813a87230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c311813b77230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c311813800467a31530c30410410410410410430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c311813800707a30c30c30c30c30c30c30c10410410410410410430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c31181380082788208208208208208208208208221045508208618439082082186185b90820820861861861fe420820821861861861897908208208618618618618a3908208218618618618618618bb90820820861861861861861861861863de42082082082082186186186186186186186186193f9082082082082086186186186186186186186186188c09d7390820820820820861861861861861861861861861861862302765e42082082082082086186186186186186186186186186186188c09daf90820820820820820820820861861861861861861861861861861861861862302700083f42082082082082082082082082186186186186186186186186186186186186186088c09c0023fd08208208208208208208208208208208218618618618618618618618618618618618618618608223027000a7f10410410410410410410410410410410410410410410410410410410442082082082082082082082082082082082082082082082082082082082082082082082082082082230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041041041041041041041041041041041041041041041041041041041000927801d0f00ddfe02edbc07c0f81d60f (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece10 : Works 4200000 7500000 2 1 2 1 2 247171506178 :=
  combine 90903018833 156268487345 (by decide) (by decide) piece8 piece9 (by decide)

private theorem piece11 : Works 4200000 7500000 2 1 2 0 1 249451055708 :=
  combine 2279549530 247171506178 (by decide) (by decide) piece7 piece10 (by decide)

private theorem block7 (k : ℕ) (hl : 4200000 ≤ k) (hu : 7500000 ≠ 0 → k ≤ 7500000) :
    rho k ≤ 24949/100000 :=
  from_tree 4200000 7500000 249451055708 k (by decide) hl hu piece11 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece12 : Works 7500000 10000000 3 1 2 0 1 2285669687 :=
  checked 80 0x23155555555508aaaaaaaa1155555518aaaaaa439373fe422aaaaaaa84555555422aaaa8c55515c77908aaaaa115545723155551bcc3b4f21155555518aaaa8de462aaaa8c555462aa8ae35c8c555546f40e422aaaa8c555546f2a84555555422aaaa8c555422aa8ae35cb7a1f6ce001b7e005a7d18aaaaaaaa1155555508aaaaa31554571de67c84555555462aaaa8c555462a8c09c4790822a8c09c539df21155508aa1040fc8c09c7b908a87e77c0023fd08aaaaa1155518a87e2fc84555422a8409c4790822a8410c15c8409c93918aa3150fc53b2f2315555462aaa3150fc5f908aa10272a8c55515c93aa7000eff0034de8c555555462aaaa8c55515c77918aaaaa31181395462a1f8f721155518a87e2fd3b918aaaaa3155518a87e2fc8c555420862302714e462a1f98f231555188c09c3b9186182086230271de42086186186186182082186188c09cef844208a888c303f1ae0014be845554208aa102714e422a6088c30c15c77918608aa3150fc6bb3f0017ff462aaa3044604e5518a87e43c8c5518607e4618218379186182186188c09c839186186182186186188c09cb3918a87e00119e8c5518607e4618618210e4618618608216e46186186186182186230272ce1118287e11188c09c3b8004ffa31546181f908218618613e421861861861861ce10410410411186186210410571de0010fe8411542082082084f908208208208219e420820820820821ce42082082082082082089784104104104104104104110821861861861861861861861860823de001f9e8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410410410410006cfa30c420820ae5518618618618219e4218618618618618208228e104462a8c1044604e29c8c30c30430c31181391f23050fc208845508207e10446188409c4798f00094f0021be01437d08aaaaa1154204e5518a87e43c84555420822a8409c5f908208a888c09c6b918aa3040fc8c543f21eddc84555422a62302714e422a84103f182230c30572ae46182082230c30c30c31181390736e462a8431181388f230c30410c30c4604e47c84543f54e001d5e8c4604e551861862102717e4618618618618618222e462a208208208618618618618618618618618618618618618618209b7841044208aa1041041087210410410c30b7082082082082230c30411182186188409c6b9870008af002d1e8c5555518aaa8c55181388f21150fcbb918aaa8431181388f230c30410c30c10e721151118138a75de4608aa30c1043118138d7230c30430c30c4604e47c8c143f082082231530c3041044608618608608679c7000aaf422aaa11542081f918138f7210455082182b84462a1f957211542081f84104104461860821820867a172115551861820843918aa30c3044604e2fc8455181388f3bec3c00437c0139f80591f01991e84555555422aaaa8455515c77908aaaaa1155508aa302711e462aa8ae63c8c5555518aaa2b8ef67e422aaaa84555422a8409c47918a87e5dc84555422a62302714e422a84103f1822302724e462a8c543f14ed1c8455081395422a84103f088c09c87908aa104105708223040fcab908a982082088c10430c3118138ef39e462aaa30c4604e23c8c30430c30c11181391f21150fd5f80083fa315555462aaa3151118138a721150fcc7918aaa8c4604e1dc8c30c1118138bf230c30c10430c30c30430c3108139c721108607e23c00243d0822a8409caa11510446181f8d723155508a87e2fd538009d780308f422aaaa84555422a8c09c4790f2115550822a6210430c1bc83908aa10430c1bc8c09c93ad72315551861820de461861861860821ce4618618618618618618618208234e422a84303f082088c543f2ae00153e8c54c4604e5518618621040fc6b918618618618618618608a3908208208208208618618618618618618208618618618618618618608209db841108aa1041057082082082230c3041bcf380094fa10455082082b90820820de42082082084f90820820820820821fe42082082082082082089790820820820820820820822be4208208208208208208208208c7908208208208208208208208208237e42082082082082082082082082082082090f90820820820820820820820820820820820820824fe10410410410410410410410410410410410410410410410400473e8c5518a87e551862a8c30415c8c30c30c30430c4604e4dc8c543f53e462a8c30c30421c8c30c304309f23050fc223118138775ae422a84104306f210410410430c33c208223050fc2082230c30c30427dc7908aa1040fc84104106f210410410410b7186082082082082082210430c30c30c30c30c10457c00263c4422a8409caa10454c421860ae3bc8c30c104109f231530c30c30c3041041118287e6bc2231555088c09c3b9186086188409c6b91821861861860861861822be1108aa1040fc208221118207e23cd380056780146f00681e0203fd08aaaaaa845555508aaa8c543f17e55c8c5555518aaa8c543f17e46230272a8c3108207e29c8455082082b9181390f52e462aaa30c3118138a7210c30c30c3108207e47c2211510411188c09c3b9277ae422aaa1045518138a72104115104462a1f907210454c104111862302711e5bc8c555462a62102714e422a22302714e7dc00307c00e7fa315555462aaa3154604e23c8c3041118138bf23150fd2f918aaa8c54c4604e29c8c30c30c1044604e41c8c30c30c10430c30c30c30c10430c311813a3f21150fc00293d0862a8430c15c8c10c30c4604e35c8c30c30430c30c30c31181397f230c30c30410430c30c30c3044604e77c20822304110861860de3bc00373d1862a8c30c306f230c30c30c30c33c8410430c30c30c30c10c51c2082082082082231530c30c304104460a1f967000b7f1108aa10272a8454c110821860de41c8c30410421c8c30c30c30c30c30c30c3041041118287e89c2088c555462a6086230271ae462a61860821862302726e104110822a20820822315104461862102714e4fd1b80055f80157f0083fe8c555555462aaaa8455515c77918aaa845518a87e29c8c551862302711e46182186230271ae462a1fa5f2315461860ae461861820862302720e1044621040fc47ad721155518a9820843918aa30c3041bc84543f27e9bc004a3d08aa30272a8411542082183784462a1f96f21154208208610e10411188c09c3b9d72104550820820de30c10410411186086188409c6ba9721154208208378c104104104104461861861860821861860822eed3c223154604e551861862302717e421861861861821ce1041108aa104305708208208841044618208378ef49e00157e00823d08aaaaa3155508a87e2fc84555422a8409c47908a9822102717e420822a608223118138772ae462aaa30c1118138a721045518138a73ee00165e8455081395422a6210c0fc5f918a986082085b918618618608208223050fcb384461862a8c30c1043118138ef230c30c30c30c30c4604e53c2082210455082082b841044608208379b7000a4f00265e845555508aaa8c103f23151108a87e2fcd3918aaa8c4604e1dc8c30c30c109f231530410c30c30c3041147088410454c10410446082230c3108138a724e8dc002d3d18aaaaa31555188c09c3b908aa302711e6bc8c5508607e46186186230271ae460a1f8446082210c3041bc77b3f21155508aa30c0fc8c543f21e422a84103f082088c104106f30e422aaa11511186088409c5392723155518207e422a8c303f21154604e23cafa4700082f001ebe006dbc0164f804fbf01105e03b53c0d57f8298df (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece13 : Works 7500000 10000000 3 3 4 0 2 90864555620 :=
  checked 121 0x8c555555462aaaa8c555546f20e422aaaa8c555462aa8ae35c84555546f40e462aaaaaa315555462aa8ae3bc8455546088c09caa3150fc87918aa3043118138a7230c30c10c30c4604e47c8c543f57e462aaa1150fc5f80055fa315555462aaa1154204e23c87908aaa8455181388f21150fcbbb4700158f462aaaa8c555462a8c30c15c8c09c87918aaa2ba0f21155518aa302711e422a8410c306f210430c30c27c8c543f40e422a84103f2104104308708223050fc8c55181388f54e42230272a8c543f1ee001cbe84555422a8410415c8c09c87908aa1040fc84104106f088c09cd3908aa1041041bc84104104109f08208223150fd33908aa1040fc84104104109f182082082088c30c1118138bf5fe420822a8410410421c6082082082082230c30c10430c4604e47d9f918a888c09caa31510430c311813907230c10430c30c3108207e53c84115420820ae4604e49c0025bc0118fa115550822a8409c53908aa104105721041041bc8409cd3908aa104105721041041087182230273de422a84104106f182082230c0fccf908aa1040fc8410410421c6082082088410c30c4604e35d73908a986182082082082230c10430c30c30c1043118139975de461861861861861820820820820823ae1118aaa8411181388f231530410430c311813937210410c30c30c30c30c30c10430c30c30c4204e9bc2088410454c10442188c09c4796f000d9f0058fe8c5555518aaa84543f17e462aaa30c3108138a721045508138a73ee462aaa311813877230c30c30c4604e3bc8c30c10410c30c30c30c30c30c69c8c30c30410410c30c30c30c30c30c30c10410430c30c30c30c30c30c139f210411510442230270ee4fc00487d18aaa8411181388f210430c3118138d7230410c30c30c4604e47c8410c30c30c30c30c30c10410430c30c30c30c4204eadc20822115420820ae10410446186088c09c5fa0700115f422aaa1154604e23c843154208618610e4204e55c8455082082b8410446230270ee69c841154208208378c1041041118218621040fc6ba7f23154204e551860820de4218a8884543f1ae8fc004b7c01faf80a56f422aaaa8455081395422a1f90f21155508aa1040fc84104106f2102731e4208aa1041057182230c0fcb7918aa30c305723150fc938004f7a1155508aa1040fc8409c7b908a986188410410c21c9b918618608213e46186186186186182082088c143f38e462a8c30c30421c8c30c30c30c2dc8c143f23150fd4f800857a11542081f95461884104106f1ae462a61861861821ce46186186186082087f9186186186186186186186186186186186186186182082088c143f6be1118aa30c3057230c30c3087230c30c30c30c10c4604e53c8c143f23050fc223118138770008df00317e8c5518139546188c09c479186186186230271de46186186186186188409ca791861861861861861861861862104105741e46186186186186186186186186186186190f91861820861821861861861861861861861861861861861861861826de104104110822a84104106f210410410427c8410410410410430ff082082082082082088c30c30c1042dc00263c0119fa31555188c09c3b9186188c09c5391861862302717e46186186230271ae462a6186186186186230272ce462a61861861861861821862302738e462a61861861861861860861821862302744e462a2082086186186186186186182186186186186230275ce462a20820820861861861861861861861860861861861862302768e462a6186186182082082082086186186186186186186186082186186186186186230270008cf46186186186186186186186186186186186186186186186186082082082082082082186186186186186186182086186186186186186186188c09c003a7d186186186186186186082082082082086186186186186186186186186186186186186186186186186186182082082082082082186186186186186186186186086186186186186186186186188c09c004ebc41041041041041044208aa1041041bc84104104109f182082082082082082082082082088c30c30c30c30c30c30c30c3041041118287e95c002ffc02df78884555422a8c303f23150fc87908aa10c4604e23c8410c3118138bf230c10430c30c4604e47c8c543f71e4218aa30430c4604e2fc8c10430c3118138ef230c30c10c30c30c31181396723050fc8c543f00096f462a8c30c306f230c30c3087230c30c30410c33c8c30c30c30c30c30430c3118139af08223050fc2088c31181388f000baf4208aa10410410c27c8410410410430c39c8410410410430c30c45c8410410410410c30c30c315f082082082082082088c30c30c30c30c39c00387d08208208aa10410410427c841041041042dc8410410410410410ff21041041041041041044bc84104104104104104104115f082082082082082082082082088c30c30c30c30c30c30c304118f00133f1041108aaa84550820820de4204e49c845508207e4208208378c46181f9bf2115420820ae30c10446186186184f9e7231530c30c30c104104460a1f997230c30c30c30c30c30c30c30c104104104460a1fa87082088c55546230270ee46186186230271ae4208218618618618618618af9186186186186082082186186186186186186093384104462a8c303f230c30c30c27c20820822115420820ae104111820820de67dd7800a2f8029bf00dd9e04a3fc4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece14 : Works 7500000 10000000 3 7 8 0 4 69377204226 :=
  checked 87 0x845555508aaa8c55515c6b918aaaaa31181395462a1f8f72315545741e462aaa10c5518a87e2fc8455082182b9182186186230271de462a1fa3f230c551860860de46186086230271ae461861860861862302726e460a1f918287e462a1f800487a3155508a87e2fc004b7d18aa10272a8c55182082b91820862302717e462a1fa0f231546081f91860860de46186086188c09c779186186186082186186188c09ccb918a87e0011fe8c55186182b9186186186085b91861861861860862302729e46186186186186186086188c09cd784460a1f84462a62302714e00195e8455082082b908208218439082082186185b841041041041041118618618621040fc8380046fa30c4604e55186186186185b90822a62302717e9bc00ae3d08aa30272a8c551861860de4604e49c843154218618610e420861861861861ce4204e99c845508207e4208618610e420861861861861ce104462a1faff211542081f9082082b908208218613e4208208218618678410410442230270eeffc8455082082b90820820de42082082084f9082082082082186188b84104104104462a2188c09c5f8004efa104115420820837908208208213e4208208208216e42082082082082087f908208208208208208208a38410410410410410411082186186186188c09c9b8007c7a30c304104104104104104104104104104420861861861861861861861860820861861861861861861861866ae00167e8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c104104104104104104104104104104104104001dde8c555461862302714e42186186230271ae461861861821861861861862ee104422a84104106f08208223153118138a740e00189e016c3d08aa10272a84550820820de4204e49c8455082082b908208208213e3118139ef2115420820ae420820837908208208213e304111813ab72115420820ae4208208210e42082082084f8c1041044204ebfc84115420820ae42082082084f908208208208219e30410410446181fb8f2115420820ae42082082084f8c30c104104104461862302714ecbc8411542082082084f908208208208219e420820820820821ce4208208208208208208978410410410410446186186186082088c09ca78006cfa1045508208208439082082082085b908208208208208739082082082082082088b84104104104104104461861861861820821862302732e001bfe8c30c30c30c30c30c30c30c30c30c30c30c30c30c104104104104104104104104104100045f882088c4604e551861862302717e462a61860862302720e46186186186186188c09ca79186182082082186186186182186186186230274de462a61861861861861861820820821861861861861861861861861884103f7ae1041044208aa1041057182082082082230c30c108748e00361e01943c4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece15 : Works 7500000 10000000 2 1 2 3 8 86952771714 :=
  checked 126 0x2315555462aaa3150fc5f918aaa8c31181388f23150fcbb918aaa8c54c4604e29c8c54c30c3118138ef231530c30c30c31181393723150fc00203d18aaa8c4604e1dc8c54c30c4604e35c8c10c30c30c31181391f230c30c10c30c30c30c4604e5fc8c30c30c30c30c30c30c30c30c4604e7dc8c54c30c30c30c30c30c10c30c30c30c30c30c30c4204eb9c84550820820de4204e49c005b3d188c09caa3041118138a7230c30c30c311813907230c30c30c30c30c30c4604e5fc8c54c30c30c30c30c30c30c30c30c4604e89c8c30c30c30c30c30c10c30c30c30c30c30c4604ea1c8c30c30c30c10410410410c30c30c30c30c30c10430c10c30c30c30c30c30c3108207e00119e22115420820ae30446181f957001f1f462aaa30c4604e23c8430c30c4604e35c8430c30c30c30c4604e4dc8c30c30c30c30c31181394f210410430c30c30c30c30c3118139c7230410410410430c30c30c30c30430c30c4604e9bc8c54c30c30410410410c30c30c30c30c30c30c30c311813aff230c30c30c30c30c30c30c30c30c30410410410430c30c30c30c30c30c30c30c30c30c4604e0012be2082082088411530c10410446186086188c09c779ff0028af422a84103f210c30c4604e2fc8410c30c3118138ef210c30c30c30c4604e47c8410430c30c30c30c4604e59c8c10410c30c30c30c30c30c30c311813a0f230c30c30410c30c30c30c30c30c30c30c3044604ea7c8c30c30410410c30c30c30c30c30c30c30c304111813acf230c30c30c30410410430c30c30c30c30c30c30c30c3041044604ed7c8c30c30c30c30c10410410430c30c30c30c30c30c30c30c304104111813bbf230c30c30c30c30c30c30410410410c30c30c30c30c30c30c30c30c10410410c4604e00113e2082082082082082082082088c30c30c30c30c10410410411186186182086186186182086230273bee5c00f67d08aa1040fc84104106f210410410410b7210410410410410e72104104104104104111721041041041041041041147210410410410410410410410463c8410410410410410410410410411bf210410410410410410410410410411d721041041041041041041041041041041207210410410410410410410410410410410410430c30cabc8410410410410410410410410410410410410410410430c30c30c30ce1c8410410410410410410410410410410410410410410410c30c30c30c30cedc2082082082082082082082082082082082082082082082082082082230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410004778040bf1041041108aa10272a8410455082082082085b9081399f211542081f908208208439082082082085b9082082082082087390813b972115420820ae4208208210e42082082084f908208208208219e420820820820820820897908208208208208208208a391813800647a11542081f90820820de4208208210e42082082084f90820820820820873908208208208208208225e1044604e00167e84115420820ae420820837908208208439082082082085b9082082082082082088b841041118138004efa11542081f90820820de42082082084f9082082082085b90820820820820821fe4208208208208208208228e104104110813800647a115420820837908208208439082082082085b9082082082082087390820820820820821fe4208208208208208208208af8410410411082182b800737a10410411542082082084f9082082082085b90820820820820821fe42082082082082082089790820820820820820820822be10410410410442186186188c09c77800827a104550820820de42082082082086790820820820820821fe42082082082082082089790820820820820820820822be420820820820820820820822ee10410410410410442186186186186088c09ca78009f7a11542081f90820820de42082082084f8410410410410410410410411086186186186186186082086230273be00163e8455082082b908208208213e10410410410410410410410410442082086186186186186186082086186230274ae0016de8c54c30c30410410410410410410410410410410410410410411186186186186186182082186186186186186186182082086186186186230277de001d5e2082082082082088c55546186188c09c5f918a9861861862302723e46186186186188c09c8f9186186186186186188c09cb39186186186186186186188c09ccb9186186186186186186186186188c09cfb9186186186186186186186186186186186188c09d439186186186186186186186186186186186186186186186186188c09dbb9186186186186186186186186186186186186186186186186186186186186186188c09c00233d18a9861861861861861820821861860861861861861861861861861861861861861861861861861861861861861861861861861861884103f000e3f4618618618618618618618618618618618608208618618218618618618618618618618618618618618618618618618618618618618618618618618618618621041041bc00437c4104104104104104104104104111862a8c30c30421c8c30c30c1042dc8c30c30c30410410ff230c30c30c3041041044bc8c30c30c30410410410c51c8c30c30c30c10410430c30c5dc8c30c30c30c10410410430c30c30c4604e89c8c30c30c30c30c10410410410c30c30c30c30c4604eadc8c30c30c30c30c30410410410c30c30c30c30c30c4604eb9c8c30c30c30c30c30c30410410430c30c30c30c30c30c311813b2f230c30c30c30c30c30c30410410c30c30c30c30c30c30c30c4604ed7c8c30c30c30c30c30c30c30c30410410430c30c30c30c30c30c30c30c30c31181380041fa30c30c30c30c30c30c30c30c30c30410410430c30c30c30c30c30c30c30c30c30c4604e0011fe8c30c30c30c30c30c30c30c30c30c30c30c30410410410c30c30c30c30c30c30c30c30c30c30c31181380053fa30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410c30c30c30c30c30c30c30c30c30c30c30c3044604e0017fe8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410c30c30c30c30c30c30c30c30c30c30c30c30c1041118138006bfa30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410430c30c30c30c30c30c30c30c30c30c30c30c3041041044604e0020fe2082082082082082082082082082082082082082082082082082210455082082b90820820843908208208213e4208208208208208222e4208208208208208208228e420820820820820820820822ee4208208208208208208208208234e4208208208208208208208208208208f790820820820820820820820820820820903908208208208208208208208208208208208249e42082082082082082082082082082082082082093f841041041041041041041041041041041041041041041041041041041041041041041041041041044618618618618618618618618618208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208200124f00813e02fbbc0860f81a81f (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece16 : Works 7500000 10000000 2 1 2 2 4 156329975940 :=
  combine 69377204226 86952771714 (by decide) (by decide) piece14 piece15 (by decide)

private theorem piece17 : Works 7500000 10000000 2 1 2 1 2 247194531560 :=
  combine 90864555620 156329975940 (by decide) (by decide) piece13 piece16 (by decide)

private theorem piece18 : Works 7500000 10000000 2 1 2 0 1 249480201247 :=
  combine 2285669687 247194531560 (by decide) (by decide) piece12 piece17 (by decide)

private theorem block8 (k : ℕ) (hl : 7500000 ≤ k) (hu : 10000000 ≠ 0 → k ≤ 10000000) :
    rho k ≤ 24949/100000 :=
  from_tree 7500000 10000000 249480201247 k (by decide) hl hu piece18 (by decide)

private theorem by_intervals (n : ℕ) (lo : 200705 ≤ n) (hi : n ≤ 10000000) :
    rho n ≤ 24949/100000 := by
  by_cases e0 : n ≤ 285000
  · exact block0 n (by omega) (fun _ => e0)
  by_cases e1 : n ≤ 410000
  · exact block1 n (by omega) (fun _ => e1)
  by_cases e2 : n ≤ 610000
  · exact block2 n (by omega) (fun _ => e2)
  by_cases e3 : n ≤ 970000
  · exact block3 n (by omega) (fun _ => e3)
  by_cases e4 : n ≤ 1500000
  · exact block4 n (by omega) (fun _ => e4)
  by_cases e5 : n ≤ 2500000
  · exact block5 n (by omega) (fun _ => e5)
  by_cases e6 : n ≤ 4200000
  · exact block6 n (by omega) (fun _ => e6)
  by_cases e7 : n ≤ 7500000
  · exact block7 n (by omega) (fun _ => e7)
  exact block8 n (by omega) (fun _ => hi)

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction Finset

private def pickSmall (n : ℕ) :=
  if n % 2 = 0 then 2 else if n % 3 = 0 then 3
  else if Nat.gcd n (Nat.factorial 1024) = 1 then n else Nat.minFac n

private theorem pickSmall_spec (n : ℕ) (hn : 1 < n) (hu : n < 2^20) :
    (pickSmall n).Prime ∧ pickSmall n ∣ n := by
  unfold pickSmall
  split_ifs with h2 h3 h
  · exact ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero h2⟩
  · exact ⟨Nat.prime_three, Nat.dvd_of_mod_eq_zero h3⟩
  · refine ⟨?_, dvd_refl _⟩
    by_contra hp
    have hg := (Nat.coprime_factorial_iff hn.ne').mp h
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    have hb := Nat.pow_le_pow_left (by omega : 1024 ≤ n.minFac) 2
    omega
  · exact ⟨Nat.minFac_prime hn.ne', Nat.minFac_dvd n⟩

private def quickSigma : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, n =>
    if n = 1 then 1 else
    let p := pickSmall n
    let v := Nat.gcd n (p^20)
    ((p*v-1)/(p-1)) * quickSigma t (n/v)

private theorem fast_primepart {n p : ℕ} (hn : 0 < n) (hu : n < 2^20)
    (hp : p.Prime) (hd : p ∣ n) :
    let v := Nat.gcd n (p^20)
    2 ≤ v ∧ v.Coprime (n/v) ∧ (p*v-1)/(p-1) = sigma 1 v := by
  let v := Nat.gcd n (p^20)
  have dvd : v ∣ n := Nat.gcd_dvd_left _ _
  have hv : 0 < v := Nat.pos_of_dvd_of_pos dvd hn
  have hpv : p ∣ v := Nat.dvd_gcd hd (dvd_pow_self _ (by decide : 20 ≠ 0))
  have hl : 2 ≤ v := hp.two_le.trans (Nat.le_of_dvd hv hpv)
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right n (p^20))
  change v = p^k at he
  refine ⟨hl, ?_, ?_⟩
  · have hc : p.Coprime (n/v) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have hk' : k < 20 := by
        have h1 : p^k < 2^20 := he ▸ (Nat.le_of_dvd hn dvd).trans_lt hu
        have h2 := Nat.pow_le_pow_left hp.two_le k
        by_contra! h3
        exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h3).trans h2)) h1
      have h1 : v*p ∣ n := by
        have hh := mul_dvd_mul_left v h
        rwa [Nat.mul_div_cancel' dvd] at hh
      have h2 : v*p ∣ p^20 := by
        rw [he, ← pow_succ]
        exact pow_dvd_pow _ hk'
      have h3 := Nat.le_of_dvd hv (Nat.dvd_gcd h1 h2)
      exact (Nat.not_lt_of_ge h3) (by nlinarith [hp.two_le])
    change v.Coprime (n/v)
    rw [he] at hc ⊢
    exact hc.pow_left k
  · change (p*v-1)/(p-1) = sigma 1 v
    rw [he, sigma_one_apply_prime_pow hp, ← pow_succ', ← geom_sum_mul_of_one_le hp.one_le]
    exact Nat.mul_div_cancel _ (by have := hp.two_le; omega : 0 < p-1)

private theorem quickSigma_spec (t n : ℕ) (hn : 0 < n) (hu : n < 2^20)
    (ht : n < 2^t) : quickSigma t n = sigma 1 n := by
  induction t generalizing n with
  | zero => simp at ht; omega
  | succ t ih =>
    rw [quickSigma]
    split_ifs with he
    · simp [he]
    have hp := pickSmall_spec n (by omega) hu
    let p := pickSmall n
    let v := Nat.gcd n (p^20)
    have dvd : v ∣ n := Nat.gcd_dvd_left _ _
    have hv : 0 < v := Nat.pos_of_dvd_of_pos dvd hn
    obtain ⟨hl, hc, hr⟩ := fast_primepart hn hu hp.1 hp.2
    change 2 ≤ v at hl
    have hpos : 0 < n/v := Nat.div_pos (Nat.le_of_dvd hn dvd) hv
    have hlt : n/v < 2^t := by
      apply (Nat.div_lt_iff_lt_mul hv).mpr
      rw [pow_succ] at ht
      exact ht.trans_le (Nat.mul_le_mul_left _ hl)
    have hrec := ih (n/v) hpos ((Nat.div_le_self n v).trans_lt hu) hlt
    change (p*v-1)/(p-1) * quickSigma t (n/v) = sigma 1 n
    rw [hrec, hr, ← isMultiplicative_sigma.map_mul_of_coprime hc, Nat.mul_div_cancel' dvd]

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction Finset OMA.S_oeis_a342100
open scoped Classical

private structure PCState where
  cnt : ℕ
  best : ℕ
  idx : ℕ
  recs : ℕ
  deriving DecidableEq

private def pcUpdate (s : PCState) (n : ℕ) : PCState :=
  let c := s.cnt + (if 2*n < quickSigma 20 n then 1 else 0)
  if s.best*n < c*s.idx then ⟨c,c,n,s.recs+1⟩ else ⟨c,s.best,s.idx,s.recs⟩

private def pcScan : ℕ → ℕ → PCState → PCState
  | 0, k, s => pcUpdate s (k+1)
  | t+1, k, s => pcScan t (k + 2^t) (pcScan t k s)

private def pcCount (k : ℕ) := ((Icc 1 k).filter IsAbundant).card

private noncomputable def pcRecords (k : ℕ) := (Icc 1 k).filter (· ∈ records)

private theorem pc_count_succ (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    ((Icc 1 (k+1)).filter P).card = ((Icc 1 k).filter P).card + if P (k+1) then 1 else 0 := by
  have he : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
    ext x
    simp only [mem_insert, mem_Icc]
    omega
  rw [he, filter_insert]
  split <;> simp

private theorem pc_count_succ_fast (k : ℕ) (hu : k+1 < 2^20) :
    pcCount (k+1) = pcCount k + if 2*(k+1) < quickSigma 20 (k+1) then 1 else 0 := by
  rw [quickSigma_spec 20 _ (by omega) hu hu, sigma_one_apply,
    Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h : (2*(k+1) < (∑ i ∈ (k+1).properDivisors, i) + (k+1)) ↔ IsAbundant (k+1) := by
    unfold IsAbundant
    omega
  simp only [pcCount, h, pc_count_succ]

private theorem pc_rho_lt (i n : ℕ) (hi : 1 ≤ i) (hn : 1 ≤ n) :
    rho i < rho n ↔ pcCount i * n < pcCount n * i := by
  have hi' : (0:ℚ) < i := by exact_mod_cast (show 0 < i by omega)
  have hn' : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold rho pcCount
  rw [div_lt_div_iff₀ hi' hn']
  norm_cast

private theorem pc_rise {k : ℕ} (hk : 1 ≤ k) (h : rho k < rho (k+1)) : IsAbundant (k+1) := by
  have hm := (pc_rho_lt k (k+1) hk (by omega)).mp h
  by_contra hn
  have he : pcCount (k+1) = pcCount k := by
    unfold pcCount
    rw [pc_count_succ, if_neg hn, add_zero]
  rw [he, Nat.mul_succ] at hm
  omega

private structure PCGood (k : ℕ) (s : PCState) : Prop where
  count : s.cnt = pcCount k
  value : s.best = pcCount s.idx
  lower : 1 ≤ s.idx
  upper : s.idx ≤ k
  witness : s.idx = 1 ∨ s.idx ∈ records
  maximum : ∀ j, 1 ≤ j → j ≤ k → rho j ≤ rho s.idx
  total : s.recs = (pcRecords k).card

private theorem pc_initial : PCGood 1 ⟨0,0,1,0⟩ := by
  have h : ¬IsAbundant 1 := by simp [IsAbundant]
  have hr : 1 ∉ records := fun he => h he.1
  have hcount : pcCount 1 = 0 := by simp [pcCount, h]
  refine ⟨hcount.symm, hcount.symm, le_rfl, le_rfl, Or.inl rfl, ?_, ?_⟩
  · intro j h1 h2
    exact le_of_eq (congrArg rho (le_antisymm h2 h1))
  · have he : pcRecords 1 = ∅ := by
      unfold pcRecords
      apply filter_eq_empty_iff.mpr
      intro x hx
      have ex : x = 1 := by simpa using hx
      exact ex.symm ▸ hr
    rw [he]
    rfl

private theorem pc_next {s : PCState} {k : ℕ} (hs : PCGood k s) (hu : k+1 < 2^20) :
    PCGood (k+1) (pcUpdate s (k+1)) := by
  have hk := hs.lower.trans hs.upper
  have hn : 1 ≤ k+1 := by omega
  have hrec : (pcRecords (k+1)).card =
      (pcRecords k).card + if k+1 ∈ records then 1 else 0 :=
    pc_count_succ _ _
  have hmax := hs.maximum
  unfold pcUpdate
  rw [hs.count, ← pc_count_succ_fast k hu]
  dsimp only
  rw [hs.value]
  split_ifs with hcomp
  · have hc := (pc_rho_lt _ _ hs.lower hn).mpr hcomp
    have hm : ∀ j, 1 ≤ j → j < k+1 → rho j < rho (k+1) :=
      fun j hj hj' => (hmax j hj (by omega)).trans_lt hc
    have hr : k+1 ∈ records := ⟨pc_rise hk (hm k hk (by omega)), hm⟩
    refine ⟨rfl, rfl, hn, le_rfl, Or.inr hr, ?_, ?_⟩
    · intro j hj hj'
      rcases eq_or_lt_of_le hj' with rfl | hj''
      · exact le_rfl
      · exact (hm j hj hj'').le
    · rw [hrec, if_pos hr, ← hs.total]
  · have hc : ¬rho s.idx < rho (k+1) := fun h => hcomp ((pc_rho_lt _ _ hs.lower hn).mp h)
    have hr : k+1 ∉ records :=
      fun h => hc (h.2 s.idx hs.lower (Nat.lt_succ_of_le hs.upper))
    refine ⟨rfl, rfl, hs.lower, hs.upper.trans (Nat.le_succ k), hs.witness, ?_, ?_⟩
    · intro j hj hj'
      rcases eq_or_lt_of_le hj' with rfl | hj''
      · exact le_of_not_gt hc
      · exact hmax j hj (by omega)
    · rw [hrec, if_neg hr, add_zero, ← hs.total]

private theorem pc_valid (t k : ℕ) (s : PCState) (hs : PCGood k s) (hu : k+2^t < 2^20) :
    PCGood (k+2^t) (pcScan t k s) := by
  induction t generalizing k s with
  | zero =>
    rw [pow_zero] at hu ⊢
    exact pc_next hs hu
  | succ t ih =>
    rw [pow_succ, mul_two, ← add_assoc] at hu ⊢
    rw [pcScan]
    exact ih _ _ (ih _ _ hs ((Nat.le_add_right _ _).trans_lt hu)) hu

end OMA.A342100

namespace OMA.A342100

private def pcMod : ℕ := 0x3b29322c40feb06aca0706e58094a93e7b2a6c8094f15bb949f4435a0478234e25ab947a600a2bc29b3a0b99933991065bbce35fa15f856707507e84a6927b85c56b0f851c4f1d2dcbae861591cff41610e251007167a3a4bf5835411ef6184319085cc02533cd1ee2a59200754b00d69204e0ea1c6d4d75be6c40944ecf409984cfb44fcc9f4de3d80ba5ff9d7df8f618a3f7f8fe7c560dee29438b5ee95dd4c5e098cfa07bbf43488489692834389bb38ce57fcf0e5ec3d0cb1340b31ae620828b45900debf6ee2e0fe6bc3ea8c176278cccbbefde4bd204a238d8eafd889d1c3a207f429682bc5e2e91785afcf97691d88c529948aa8bb77901bff362f08601c933ae100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def pcMask (u : ℕ) : ℕ :=
  if 4095 < u then 0 else
  (0x69a99aa9aa9899a899a9aa99a9a99aa99898a9a898a9a999a9a89aa9a999a9a99aa9a89989a999a9aa98a9a998a98a99a9a899a9a299a9a99aa9a998a9999aa9a998a9a099a9aa99a9a998a9aa99a9a99899aa99a9a99aa9a998a9a899a9aa9999a899a9a898a9a99a29a998a9a89889aa99a9a89aa9a998a98998a9a898a9a999a9a898a9a999a98a9889a99aa9aa99a9a89aa9a999a9a898a9a899a9a49989aa98a9a99aa99a98a9a99a99a899a9a999a9a99829a89aa9aa9889a999a9a999a9a99aa9aa99a9a89a99aa99a9a898a9a99929999aa9aa9899a999a9a898a9a998a99a98a9a898a9a999a9a89aa9a999a9a998a9a898a9a099a98a98a9a99aa9a898a9a89989a299a9a89aa9a999a9999aa9a99999a899a9aa99a9a99aa98899a9a89aa98099a9a99aa9a998a98899a9aa9899a899a9a898a9a99a69a998a9a998a9a299a9a898a9a998a9a89aa9a89999a999a9aa99a9a999a9aa99a9a89aa9a899a9a898a9a998a9889aa9aa99a9a19989aa98a9a998a99a99a9a99aa9a299a9a999a9a998a9989aa9a898a9a899a9a998a9a99a299a99a9a89a99a899a9a99aa9a99829a99aa9aa99a9a899a9aa9989a998a98a98a9a898a9a999a9a89aa9a99929a99aa9aa98a9a899a9aa98a9a998a9aa98a9a89999a499a9a89aa9a999a9989aa9a99889a099a9a899a9a99aa9a898a9a89a99aa9929a998a9a998a98899a9aa9899a199a9aa98a9999a29a999a9a998a9aa99a9a99aa9a999a9a898a9aa98a9a999a9a899a9a999a99a98a9a99a89aa99a9a89aa9a998a9a898a9aa99a9a099a9aa99a9a99a299898a9a99aa9aa99a9a899a9a99989889aa9aa99a98999a9a998a9a99aa9a899a9a89899aa99a9a89aa9a99869a998a9aa9889a899a9aa98a9a99aa9a899a9a99aa9a199a9a99aa9a999a98898a9aa9899a899a9aa99a9a99aa9aa98a9a999a9a099a9a99aa9a998a9989aa9a999a9a899a9a899a9a99889aa98a9a89a89aa99a9a99aa9a999a98899a9a89899a999a9aa98a9a998298999a9a89aa9aa99a9a89aa9a998a9a99aa98a98a9a999a9aa98a9a999a9aa98a9a898a9aa99a9a998a9a998a9a99aa9aa9989a499a9aa99a9a99aa99a98a9a99aa9a899a9a899a9a998a9889aa9a999a9a899a9a998a9a99aa9aa99a9a89a99aa99a9a899a9a99929a99aa9aa98a9a999a9aa98a9a998a9aa98a9a89a99a999a9a89aa9a999a9a99aa9aa98a9a099a9a998a9a99aa99a99a9a899a9a299a9a89aa9a999299898a9a998a9a999a9aa99a9a99aa9aa98a9a99a89aa99a9a99aa9a998a98999a9aa9999a899a9aa98a9a99a298999a9a89a89aa99a9a99aa9a998a9889aa9aa9889a999a9aa99a9a999a98a9889a99a89aa99a9889aa9a998a9889aa9aa9989a999a9aa99a9a99aa99898a9a99889a899a9a899a9a998a9a89aa8 >>> (2*u)) % 4

private def pcFlag (n : ℕ) : ℕ :=
  if n ≤ 4095 then if 2*n < quickSigma 20 n then 1 else 0 else
  let i := pcMask (Nat.gcd n pcMod)
  if i = 0 then if 2*n < quickSigma 20 n then 1 else 0
  else if i = 1 then 1 else 0

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction Finset

private theorem pc_rough_quotient {n : ℕ} (hn : 0 < n) (hu : n < 2^20) :
    let a := Nat.gcd n pcMod
    a.Coprime (n/a) ∧ (∀ p : ℕ, p.Prime → p ∣ n/a → 37 ≤ p) := by
  let a := Nat.gcd n pcMod
  have ha : a ∣ n := Nat.gcd_dvd_left _ _
  have hm : pcMod = (Nat.factorial 36)^20 := by decide +kernel
  have hrough : ∀ p : ℕ, p.Prime → p ∣ n/a → 37 ≤ p := by
    intro p hp hpr
    by_contra! hsmall
    have hg : p^20 ∣ pcMod := by
      rw [hm]
      exact pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr (by omega)) _
    have hd := hpr.trans (Nat.div_dvd_of_dvd ha)
    let v := Nat.gcd n (p^20)
    have hv : v ∣ a := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hg)
    have hdv : p ∣ v := Nat.dvd_gcd hd (dvd_pow_self _ (by decide : 20 ≠ 0))
    have hc : v.Coprime (n/v) := (fast_primepart hn hu hp hd).2.1
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hdv
      (hpr.trans (Nat.div_dvd_div_left ha hv))) hc
  refine ⟨Nat.coprime_of_dvd (fun p hp hpa hpr => ?_), hrough⟩
  have hd : p ∣ pcMod := hpa.trans (Nat.gcd_dvd_right _ _)
  rw [hm] at hd
  exact (not_lt_of_ge (hrough p hp hpr)) (Nat.lt_succ_of_le
    (hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hd)))

private theorem pc_rough_sigma (j r : ℕ) (hr : 0 < r) (hu : r < 2^20)
    (ht : r < 37^(j+1)) (h : ∀ p : ℕ, p.Prime → p ∣ r → 37 ≤ p) :
    sigma 1 r * 36^j ≤ r * 37^j := by
  induction j generalizing r with
  | zero =>
    have he : r = 1 := by
      by_contra hn
      have hp := h _ (Nat.minFac_prime hn) (Nat.minFac_dvd r)
      exact (not_lt_of_ge (hp.trans (Nat.minFac_le hr))) (by simpa using ht)
    simp [he]
  | succ j ih =>
    by_cases h1 : r = 1
    · simp [h1, Nat.pow_le_pow_left (by decide : 36 ≤ 37) (j+1)]
    let p := r.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hd : p ∣ r := Nat.minFac_dvd r
    have h37 := h p hp hd
    let v := Nat.gcd r (p^20)
    have hv : v ∣ r := Nat.gcd_dvd_left _ _
    have hvp : 0 < v := Nat.pos_of_dvd_of_pos hv hr
    have hpv : p ∣ v := Nat.dvd_gcd hd (dvd_pow_self _ (by decide : 20 ≠ 0))
    have hv37 := h37.trans (Nat.le_of_dvd hvp hpv)
    have hs : sigma 1 v * 36 ≤ v*37 := by
      have he : (p*v-1)/(p-1) = sigma 1 v := (fast_primepart hr hu hp hd).2.2
      rw [← he]
      apply le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
      have hd' := Nat.div_mul_le_self (p*v-1) (p-1)
      rw [mul_right_comm _ 36]
      refine (Nat.mul_le_mul_right _ hd').trans ?_
      rw [Nat.mul_sub, mul_one]
      have hle := Nat.mul_le_mul_left v h37
      apply Nat.le_sub_of_add_le
      nlinarith only [hle, Nat.sub_le (p*v) 1]
    have hpos : 0 < r/v := Nat.div_pos (Nat.le_of_dvd hr hv) hvp
    have hlt : r/v < 37^(j+1) := by
      apply (Nat.div_lt_iff_lt_mul hvp).mpr
      rw [pow_succ 37 (j+1)] at ht
      exact ht.trans_le (Nat.mul_le_mul_left _ hv37)
    have hrq := ih (r/v) hpos ((Nat.div_le_self r v).trans_lt hu) hlt
      (fun q hq hqr => h q hq (hqr.trans (Nat.div_dvd_of_dvd hv)))
    have hc : v.Coprime (r/v) := (fast_primepart hr hu hp hd).2.1
    have he : sigma 1 r = sigma 1 v * sigma 1 (r/v) := by
      rw [← isMultiplicative_sigma.map_mul_of_coprime hc, Nat.mul_div_cancel' hv]
    rw [he]
    calc
      _ = (sigma 1 v * 36) * (sigma 1 (r/v)*36^j) := by ring
      _ ≤ (v*37)*((r/v)*37^j) := Nat.mul_le_mul hs hrq
      _ = (v*(r/v)) * 37^(j+1) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' hv]

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction Finset

private def pcCheck (a : ℕ) : Bool :=
  if pcMask a = 0 then true else
  if pcMask a = 1 then decide (2*a ≤ quickSigma 20 a)
  else decide (quickSigma 20 a * 37^3 ≤ 2*a*36^3)

private def pcTree : ℕ → ℕ → Bool
  | 0, k => pcCheck k
  | t+1, k => pcTree t k && pcTree t (k + 2^t)

set_option maxHeartbeats 6000000 in
private theorem pcTable : pcTree 12 0 = true := by decide +kernel

private theorem pcTree_valid (t k a : ℕ) (ht : pcTree t k = true) (h1 : k ≤ a)
    (h2 : a < k+2^t) : pcCheck a = true := by
  induction t generalizing k with
  | zero =>
    rw [pow_zero] at h2
    have := show k = a by omega
    subst k
    exact ht
  | succ t ih =>
    rw [pcTree, Bool.and_eq_true] at ht
    rw [pow_succ, mul_two, ← add_assoc] at h2
    rcases lt_or_ge a (k+2^t) with h | h
    · exact ih k ht.1 h1 h
    · exact ih _ ht.2 h h2

private theorem pc_flag_spec {n : ℕ} (hn : 4095 < n) (hu : n < 2^20) :
    pcFlag n = if 2*n < quickSigma 20 n then 1 else 0 := by
  let a := Nat.gcd n pcMod
  have ha : a ∣ n := Nat.gcd_dvd_left _ _
  have hp : 0 < a := Nat.pos_of_dvd_of_pos ha (by omega)
  have he : a*(n/a) = n := Nat.mul_div_cancel' ha
  have hpos : 0 < n/a := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < n) ha) hp
  obtain ⟨hc, hr⟩ := pc_rough_quotient (by omega : 0 < n) hu
  have hs : quickSigma 20 n = sigma 1 a * sigma 1 (n/a) := by
    rw [quickSigma_spec _ _ (by omega) hu hu, ← isMultiplicative_sigma.map_mul_of_coprime hc,
      Nat.mul_div_cancel' ha]
  unfold pcFlag
  rw [if_neg (not_le_of_gt hn)]
  dsimp only
  by_cases hz : pcMask a = 0
  · rw [if_pos hz]
  rw [if_neg hz]
  have hmin : a ≤ 4095 := by
    by_contra! h
    exact hz (by simp only [pcMask, if_pos h])
  have ht := pcTree_valid 12 0 a pcTable (by omega) (by omega)
  rw [pcCheck, if_neg hz, quickSigma_spec 20 a hp (by omega) (by omega)] at ht
  rw [hs]
  by_cases h : pcMask a = 1
  · rw [if_pos h] at ht ⊢
    have ht' := of_decide_eq_true ht
    have hgt : 1 < n/a := by
      by_contra! h1
      have hh := Nat.mul_le_mul_left a h1
      rw [he, mul_one] at hh
      omega
    have hlarge : n/a < sigma 1 (n/a) := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      have hsum : 0 < ∑ d ∈ (n/a).properDivisors, d := by
        exact Finset.sum_pos (fun _ hd => Nat.pos_of_mem_properDivisors hd)
          ⟨1, Nat.one_mem_properDivisors_iff_one_lt.mpr hgt⟩
      omega
    have hB : 2*n < sigma 1 a * sigma 1 (n/a) := by
      calc
        _ = 2*a*(n/a) := by rw [mul_assoc, he]
        _ < 2*a*sigma 1 (n/a) := Nat.mul_lt_mul_of_pos_left hlarge (by omega)
        _ ≤ _ := Nat.mul_le_mul_right _ ht'
    rw [if_pos hB]
  · rw [if_neg h] at ht ⊢
    have ht' := of_decide_eq_true ht
    have hrough := pc_rough_sigma 3 (n/a) hpos ((Nat.div_le_self n a).trans_lt hu)
      (by have := Nat.div_le_self n a; omega) hr
    have hB : sigma 1 a * sigma 1 (n/a) ≤ 2*n := by
      apply le_of_mul_le_mul_right _ (by decide : 0 < (36:ℕ)^3)
      calc
        _ = sigma 1 a * (sigma 1 (n/a)*36^3) := by rw [mul_assoc]
        _ ≤ sigma 1 a * ((n/a)*37^3) := Nat.mul_le_mul_left _ hrough
        _ = (sigma 1 a * 37^3)*(n/a) := by ring
        _ ≤ 2*a*36^3*(n/a) := Nat.mul_le_mul_right _ ht'
        _ = 2*(a*(n/a))*36^3 := by ring
        _ = _ := by rw [he]
    rw [if_neg (not_lt.mpr hB)]

end OMA.A342100

namespace OMA.A342100

open OMA.S_oeis_a342100

/-- Count and greatest excess over all initial subintervals including the empty one. -/
private def pcBlock : ℕ → ℕ → ℕ × ℕ
  | 0, k =>
    let c := pcFlag (k+1)
    (c, 100000*c - 24949)
  | t+1, k =>
    let l := pcBlock t k
    let r := pcBlock t (k + 2^t)
    (l.1 + r.1, max l.2 (100000*l.1 + r.2 - 24949*2^t))

private theorem pc_block_valid (t k : ℕ) (hk : 4095 ≤ k) (hu : k+2^t < 2^20) :
    pcCount (k+2^t) = pcCount k + (pcBlock t k).1 ∧
    ∀ j, k ≤ j → j ≤ k+2^t →
      100000*pcCount j + 24949*k ≤ 100000*pcCount k + 24949*j + (pcBlock t k).2 := by
  induction t generalizing k with
  | zero =>
    rw [pow_zero] at hu ⊢
    rw [pcBlock, pc_flag_spec (by omega : 4095 < k+1) hu]
    dsimp only
    rw [pc_count_succ_fast k hu]
    refine ⟨rfl, ?_⟩
    intro j h1 h2
    have hj : j = k ∨ j = k+1 := by omega
    rcases hj with rfl | rfl
    · omega
    · rw [pc_count_succ_fast k hu]
      omega
  | succ t ih =>
    rw [pow_succ, mul_two, ← add_assoc] at hu ⊢
    obtain ⟨hl, sl⟩ := ih k hk ((Nat.le_add_right _ _).trans_lt hu)
    obtain ⟨hr, sr⟩ := ih (k+2^t) (hk.trans (Nat.le_add_right _ _)) hu
    rw [pcBlock]
    dsimp only
    refine ⟨by rw [hr, hl, add_assoc], ?_⟩
    intro j h1 h2
    let c := pcBlock t k
    let d := pcBlock t (k+2^t)
    have hL : c.2 ≤ max c.2 (100000*c.1+d.2-24949*2^t) := le_max_left _ _
    have hR : 100000*c.1+d.2-24949*2^t ≤ max c.2 (100000*c.1+d.2-24949*2^t) := le_max_right _ _
    rcases le_total j (k+2^t) with hj | hj
    · exact (sl j h1 hj).trans (Nat.add_le_add_left hL _)
    · have h := sr j hj h2
      rw [hl] at h
      omega

private def PCPrefix (k c : ℕ) : Prop :=
  pcCount k = c ∧ ∀ j, 8193 ≤ j → j ≤ k → 100000 * pcCount j ≤ 24949 * j

private theorem pc_attach {k c b e : ℕ} (he : pcBlock 12 k = (b,e))
    (h : PCPrefix k c) (hk : 4095 ≤ k) (hu : k+4096 < 2^20)
    (hs : 100000*c+e ≤ 24949*k) : PCPrefix (k+4096) (c+b) := by
  have H := pc_block_valid 12 k hk hu
  rw [he] at H
  change pcCount (k+4096) = pcCount k + b ∧
    ∀ j, k ≤ j → j ≤ k+4096 →
      100000*pcCount j + 24949*k ≤ 100000*pcCount k + 24949*j + e at H
  rw [h.1] at H
  refine ⟨H.1, ?_⟩
  intro j hj hj'
  rcases le_total j k with h1 | h1
  · exact h.2 j hj h1
  · have := H.2 j h1 hj'
    omega

end OMA.A342100

namespace OMA.A342100

open Finset OMA.S_oeis_a342100
open scoped Classical

private theorem pc_commit {k : ℕ} {s u : PCState} (he : pcScan 12 k s = u)
    (hs : PCGood k s) (hu : k+4096 < 2^20) : PCGood (k+4096) u := by
  rw [← he]
  exact pc_valid 12 _ _ hs hu

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem pc_chunk_0 :
    pcScan 12 1 ⟨0,0,1,0⟩ = ⟨1015,862,3474,67⟩ := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem pc_chunk_1 :
    pcScan 12 4097 ⟨1015,862,3474,67⟩ = ⟨2040,1810,7254,115⟩ := by decide +kernel


private theorem pc_final : PCGood 8193 ⟨2040,1810,7254,115⟩ := by
  have h := pc_commit pc_chunk_0 pc_initial (by decide)
  exact pc_commit pc_chunk_1 h (by decide)

private theorem pc_ratio : rho 7254 = 1810/7254 := by
  have h : 1810 = pcCount 7254 := pc_final.value
  change (pcCount 7254 : ℚ) / ((7254:ℕ):ℚ) = _
  rw [← h]
  norm_num

private theorem pc_first : PCPrefix 8193 2040 := by
  have he : pcCount 8193 = 2040 := pc_final.count.symm
  refine ⟨he, ?_⟩
  intro j hj hj'
  have : j = 8193 := by omega
  rw [this,he]
  decide

set_option maxHeartbeats 6000000 in
private theorem scan8193 : pcBlock 12 8193 = (1014,342901) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan12289 : pcBlock 12 12289 = (1008,75255) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan16385 : pcBlock 12 16385 = (1011,229029) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan20481 : pcBlock 12 20481 = (1011,279743) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan24577 : pcBlock 12 24577 = (1015,293615) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan28673 : pcBlock 12 28673 = (1017,317891) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan32769 : pcBlock 12 32769 = (1015,236169) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan36865 : pcBlock 12 36865 = (1021,378439) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan40961 : pcBlock 12 40961 = (1017,184231) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan45057 : pcBlock 12 45057 = (1014,25153) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan49153 : pcBlock 12 49153 = (1021,644411) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan53249 : pcBlock 12 53249 = (1013,171135) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan57345 : pcBlock 12 57345 = (1025,932253) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan61441 : pcBlock 12 61441 = (1011,292391) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan65537 : pcBlock 12 65537 = (1019,331477) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan69633 : pcBlock 12 69633 = (1017,355141) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan73729 : pcBlock 12 73729 = (1016,296675) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan77825 : pcBlock 12 77825 = (1015,125969) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan81921 : pcBlock 12 81921 = (1018,430049) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan86017 : pcBlock 12 86017 = (1013,285659) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan90113 : pcBlock 12 90113 = (1009,75051) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan94209 : pcBlock 12 94209 = (1017,96023) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan98305 : pcBlock 12 98305 = (1013,179539) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan102401 : pcBlock 12 102401 = (1014,333313) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan106497 : pcBlock 12 106497 = (1015,25153) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan110593 : pcBlock 12 110593 = (1010,77091) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan114689 : pcBlock 12 114689 = (1012,179947) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan118785 : pcBlock 12 118785 = (1007,234945) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan122881 : pcBlock 12 122881 = (1012,189943) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan126977 : pcBlock 12 126977 = (1015,165137) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan131073 : pcBlock 12 131073 = (1008,179131) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan135169 : pcBlock 12 135169 = (1012,99123) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan139265 : pcBlock 12 139265 = (1009,75051) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan143361 : pcBlock 12 143361 = (1005,76071) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan147457 : pcBlock 12 147457 = (1012,306467) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan151553 : pcBlock 12 151553 = (1015,334537) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan155649 : pcBlock 12 155649 = (1003,176683) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan159745 : pcBlock 12 159745 = (1008,137679) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan163841 : pcBlock 12 163841 = (1012,78723) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan167937 : pcBlock 12 167937 = (1014,235557) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan172033 : pcBlock 12 172033 = (1012,189331) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan176129 : pcBlock 12 176129 = (1010,129029) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan180225 : pcBlock 12 180225 = (1015,378519) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan184321 : pcBlock 12 184321 = (1008,405243) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan188417 : pcBlock 12 188417 = (1011,189127) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan192513 : pcBlock 12 192513 = (1008,244737) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan196609 : pcBlock 12 196609 = (1017,348205) := by decide +kernel
set_option maxHeartbeats 1800000 in
private theorem pc_last : PCPrefix 200705 49654 := by
  have h := pc_first
  have h := pc_attach scan8193 h (by decide) (by decide) (by decide)
  have h := pc_attach scan12289 h (by decide) (by decide) (by decide)
  have h := pc_attach scan16385 h (by decide) (by decide) (by decide)
  have h := pc_attach scan20481 h (by decide) (by decide) (by decide)
  have h := pc_attach scan24577 h (by decide) (by decide) (by decide)
  have h := pc_attach scan28673 h (by decide) (by decide) (by decide)
  have h := pc_attach scan32769 h (by decide) (by decide) (by decide)
  have h := pc_attach scan36865 h (by decide) (by decide) (by decide)
  have h := pc_attach scan40961 h (by decide) (by decide) (by decide)
  have h := pc_attach scan45057 h (by decide) (by decide) (by decide)
  have h := pc_attach scan49153 h (by decide) (by decide) (by decide)
  have h := pc_attach scan53249 h (by decide) (by decide) (by decide)
  have h := pc_attach scan57345 h (by decide) (by decide) (by decide)
  have h := pc_attach scan61441 h (by decide) (by decide) (by decide)
  have h := pc_attach scan65537 h (by decide) (by decide) (by decide)
  have h := pc_attach scan69633 h (by decide) (by decide) (by decide)
  have h := pc_attach scan73729 h (by decide) (by decide) (by decide)
  have h := pc_attach scan77825 h (by decide) (by decide) (by decide)
  have h := pc_attach scan81921 h (by decide) (by decide) (by decide)
  have h := pc_attach scan86017 h (by decide) (by decide) (by decide)
  have h := pc_attach scan90113 h (by decide) (by decide) (by decide)
  have h := pc_attach scan94209 h (by decide) (by decide) (by decide)
  have h := pc_attach scan98305 h (by decide) (by decide) (by decide)
  have h := pc_attach scan102401 h (by decide) (by decide) (by decide)
  have h := pc_attach scan106497 h (by decide) (by decide) (by decide)
  have h := pc_attach scan110593 h (by decide) (by decide) (by decide)
  have h := pc_attach scan114689 h (by decide) (by decide) (by decide)
  have h := pc_attach scan118785 h (by decide) (by decide) (by decide)
  have h := pc_attach scan122881 h (by decide) (by decide) (by decide)
  have h := pc_attach scan126977 h (by decide) (by decide) (by decide)
  have h := pc_attach scan131073 h (by decide) (by decide) (by decide)
  have h := pc_attach scan135169 h (by decide) (by decide) (by decide)
  have h := pc_attach scan139265 h (by decide) (by decide) (by decide)
  have h := pc_attach scan143361 h (by decide) (by decide) (by decide)
  have h := pc_attach scan147457 h (by decide) (by decide) (by decide)
  have h := pc_attach scan151553 h (by decide) (by decide) (by decide)
  have h := pc_attach scan155649 h (by decide) (by decide) (by decide)
  have h := pc_attach scan159745 h (by decide) (by decide) (by decide)
  have h := pc_attach scan163841 h (by decide) (by decide) (by decide)
  have h := pc_attach scan167937 h (by decide) (by decide) (by decide)
  have h := pc_attach scan172033 h (by decide) (by decide) (by decide)
  have h := pc_attach scan176129 h (by decide) (by decide) (by decide)
  have h := pc_attach scan180225 h (by decide) (by decide) (by decide)
  have h := pc_attach scan184321 h (by decide) (by decide) (by decide)
  have h := pc_attach scan188417 h (by decide) (by decide) (by decide)
  have h := pc_attach scan192513 h (by decide) (by decide) (by decide)
  have h := pc_attach scan196609 h (by decide) (by decide) (by decide)
  exact h

private theorem prefix_ratio (n : ℕ) (lo : 8193 ≤ n) (hi : n ≤ 200705) :
    rho n ≤ 24949/100000 := by
  have h := pc_last.2 n lo hi
  have h' : pcCount n * 100000 ≤ 24949 * n := by
    rw [mul_comm _ 100000]
    exact h
  have hn : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  change (pcCount n : ℚ) / (n : ℚ) ≤ _
  exact (div_le_div_iff₀ hn (by norm_num : (0 : ℚ) < 100000)).mpr (by exact_mod_cast h')

theorem tenMillion_bound (n : ℕ) (lo : 8193 ≤ n) (hi : n ≤ 10000000) :
    rho n ≤ 24949/100000 := by
  rcases le_total n 200705 with h | h
  · exact prefix_ratio n lo h
  · exact by_intervals n h hi

theorem strict_H2 (n : ℕ) (lo : 10000 < n) (hi : n ≤ 10000000) :
    rho n < rho 7254 := by
  rw [pc_ratio]
  exact lt_of_le_of_lt (tenMillion_bound n (by omega) hi) (by norm_num)

end OMA.A342100

theorem OMA.solution : OMA.R_oeis_a342100_R2.H2 := by
  intro n lo hi
  exact (OMA.A342100.strict_H2 n lo hi).le
