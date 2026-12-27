import OMAReductions.R_oeis_a342100_R2

-- Step oeis-a342100.R2.H3
-- Credit: @YaYaYaYaDenia
/-
# A strict density bound for R2.H3 of OEIS A342100

The lower cutoff of the first tree is 10^7 and the final tree
stops at 10^12. The intermediate estimates use consecutive closed
intervals. The certificates choose between direct counting, small
cofactor bounds and moments at the new cutoffs. We expand promising
leaves in intervals 13 and 14 by at most three additional levels and
discard splits that do not improve the bound. The resulting upper
bound is 24945/100000. The kernel checks each numerical claim independently
of the search that chose the branches. A prefix scan checks rho 7254.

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
    (hc : r * 100000 ≤ 24945 * 1000000000000) :
    rho k ≤ 24945/100000 := by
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
  have h : ((Finset.Icc 1 k).filter IsAbundant).card * 100000 ≤ 24945 * k := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 1000000000000)
    calc
      _ = ((Finset.Icc 1 k).filter IsAbundant).card * 1000000000000 * 100000 := by ac_rfl
      _ ≤ r * k * 100000 :=
        Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ count_le).trans hs)
      _ = r * 100000 * k := by ac_rfl
      _ ≤ 24945 * 1000000000000 * k := Nat.mul_le_mul_right _ hc
      _ = _ := by ac_rfl
  have hk : 0 < (k : ℚ) := by exact_mod_cast hL.trans_le hl
  unfold rho
  exact (div_le_div_iff₀ hk (by norm_num : (0 : ℚ) < 100000)).mpr (by exact_mod_cast h)


set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece12 : Works 10000000 13500000 3 1 2 0 1 2245944715 :=
  checked 80 0x118aaaaaaaab08aaaaaaac62aaaaac62aaaaa9064bcf9a31555555584555555845555631554531ce8c555563155453462aaaa3597b66e8c5555558c555546b462aaab18aab18aaa298cf462aaaa359f7422aaab18aaaa8d656115555563155558c5558c55514c6796341ed3c00357c00b03c62aaaaaab08aaaaab08aaaac62aa8a639cc9a315555563155558c5558c56302310e841158c08c4f9cb422aac22b0860768c08c75a3150ece5800453c22aaab18aab18a8762dd08aab18ac604621d1862b1861829a30232368c563150ec4fb0f462aaab18aab18a8762dd08ac6046563155453236a3c0039dc00cc3c62aaaaac62aaab18aaa298e7462aaab191811958c543b1d6845558c543b16e97d18aaaac62aac62a1d8b7462aac61864604627d18a8765fd18aab19181186f461861861918118e7461861861861861861861861918119d7090822a646181d8cf000a1784555841158c08c4fa11530c8c30c14c73a30c3158c543b19ec8c005d1e3155630c8c08cac62a1d903462b1860768c30c306b46186186186460463fd18618618618618619181195f462a1d800447c62b1860768c30c30c20d1861861861859a30c30c30c30c30c3230232be123050ec246460461bc0026de3158c303b46186186184da30c30c30c30c30e308208208209186186421860a639c00213e1045610410410426c6190820820820861861862561041041041041041041048c30c30c30c30c30c30c30c30c30c11eb000bff8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410410410410006cbc6190821829958c30c30c30c30cb461861861861861861862861048c5630c32302313e8c30c30c30c32302322e8c143b082422b08207630c8c32102310e5fc0023fc00837804bbf8c555561158c08cac62a1d903422aac20862b18118b7420862a64604633d18ac6181da3150ec81b57422aac22a64604627d08ac2081d8c3230c30532968c30c30c8c30c30c30c8c08c7f9ab462b1864604621d1861861861864604645d08a876a3c0038de3230232b186186420462dd1861861861861861889a31530c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30cdac20824618ac61861861068430c30c30c2cc618208208209186186091861861918118cf2f60010fe0058be3155558c5558c56302310e84543b2ce8c5558c32302310e8c30c30c30c30c38d08a99181189f5ae8c3158c30c30c8c08c67a30c30c30c30c8c08c8ba3050ec20820918a9861860864618618618618659bf000a6f8c5558c5630c0ed18118eb4618ac61860a6123150eca5a11584103b1861860918618618618219682d08aab1861861841a3158c30c32302316e8456302310e72d7980082b80261f00ad8e03105e115555563155558c55514c73a3155558c5558c56302310e8c55514cbfa3155558c55514c73b23462aaab08aab08ac604621d18a87659d18aab08a99181189f422b08207630c8c08c8da3158c543b13ec9d08ac60465611584103b191811903422b08218298c3230c0eca5a11530c30c3230c30c30c8c08c739c3462aac619181188746186186186191811917422a1daa7000ff78c555563155631532302313e84543b2fe8c5558c8c08c37a30c30c8c08c5ba30c30c30c30c30c30c30c32102337e8c8c303b10e00118f0822b1811958454c3230c0ec67a315563150ec5ba8f00130f005dff08aaaac22aac62b18118872068c555841153230c30c1ac7fa3158c30c306b4604646d5fa3155630c30c1ad1861861861861871a30c30c30c30c30c30c30c30c31a3462b18607630c323150eca5800533c62a6460465630c30c84103b19e8c30c30c30c30c30c30c50d18618618618618618618618618618618618618618618618618618618619d984123158c30c14c6186082091861820d676c00495e104561041053420820835a10410410426d0820820820820821f684104104104104104112b4208208208208208218618ada10410410410410410430c30c62d0820820820820820861861861863768410410410410410410c30c30c30c30c321b42082082082082082082082186186186186186193d8410410410410410410410410410410410410410410410410011a3c62b18a8765630c5630c305346186186186186460464bd18a876a2d18ac61861861068c30c30c309b460a1d848c8c08c37abf462b1861860d68c30c30c30c30cb186091828761041230c30c30c26dbda11584103b4208208358c30c30c1041041041048c30c30c30c30c30c30c115b7de121158c08cac208a9918618298e746186186184da31530c30c30c30c30c3230d0ecd3848c5558c8c08c37a30c30c32102319e8c30c30c30c30c30c30c115b0908ac6181d8c10c8c8c303b10e65c0029fc009f38030e700f95f08aaaaab18aaaac62aac62a1d8b72968c55556315563150ec5ba3230232b18642081d89f422b0821829a30232069ed18aab18619181189f4618618618642081d9170908a9861919181186f236edd18aab1862b181189f420862a61918a8763fd0822a6186191864604621cb1a3155631532102313e8454c8c08c4f9e3000bb700380f18aaaac62aac62b1811887461861918118b7462a1da47462aac62a64604627d1861861861918118ff46186186186186186186186186186191811a37422a1d800507c618ac61860a68c30c30c8c08c67a30c30c30c30c30c30c8c08cbba30c30c30c30c30c30c30c30c8c08ceb841048c30c8c30c306b1ce001aff1862b1861860d68c30c30c30c30cb461861861861861861862861041041041041231530c30c30c30c8c343b2be00169e2422b1811958454c3230c30c1ac7fa30c30c3083461861861861861861861861861918287687c20918aab18a9861918118cf462a6186186186460464bc20824218a9860861918a982461864204627c99a27000a770029fe01021e315555563155558455514c73a315563158c543b13e8c5630c8c08c43a30c30c32302319e8c543b48e8c5630c305346186186186460463fc2091918607621d5fa3155631530c3083462b1861860d68c543b26696c0047be3158c08cac618ac618618358c8c543b2c68c5610c30c30831861919181186f38e8411584104306b186186182091861861908118cf50e845610410c1ac6186186082082461861861861861861861822e6d0c2462b1811958c30c32302316e8c30c30c30c30c38c2082462b18618298c30c3048c10c8c30c306b1ce8fc0029dc00fe3c62aaab18aab18a8762dd08aab08ac604621d08a986460462dd08218a9860919181186f2968c5558c30c8c08c4fa10456302313e78c002b1e1158c08cac22a646181d8b7462a61861861668c30c30c30c30c323050ecaf848c30c5630c30c30c8c08c73a30c30c30c30c30c8c08ca384104841158430c14c61824618618359ab000a0f00256f08aaaac22aac6081da315321150ec5b997462aac6460461bd1861861861368c54c30c30c30c30c30c50c2420862a618218246182461864204627c8da27000b078c55556315563230230de8456302310e66d18ac6181da30c30c32302319e8c343b09182191861860d639d91a315563158c303b462a1d903422b08607630c1230c3041acbda315561151230c32102313e46d18aab1820768c5630c0ed08ac604621ca7a2f7de001cee00687c0156f804d070107ee039a1c0cf03828267 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece13 : Works 10000000 13500000 3 3 4 0 2 90811190767 :=
  checked 121 0x8c5555558c555563155551ac7fa3155558c5558c55514c67a3155551acfba315555563155558c55514c73a3155630c8c08cac62a1d903462b18619181189f46186186186191811917462a1daa7462aac62a1d8b7000a5f8c55556315561158c08c43903422aac22b1811887462a1d96764e0029af18aaaac62aac62b1861829a30232068c55514cfda315563158c08c43a3158c30c306b46186186184da3150ecfba3158c303b4618618610630c8c143b462b181188751e8c8c08cac62a1d8eb000ddf8c5558c5630c30534604640d18ac6181da30c30c1ac64604665d08ac20821835a10410c30c26c61861918a87695d08ac2081da10410410c26c6186186082461861918118b75d684104561041041083186186182082091861861861864604645d97a3153230232b18a9861861918118ff4618618618618642081d9474208ac21860a68c08c8d80049380222f84555841158408c4fa1158410414d0820860d68c08ccba1158410414d08208618418c3230233be845610410c1ac61861918607664d08ac2081da1041043083186186182461861864604633d69a11530c30c30c3041048c30c30c30c30c30c30c8c08cc7ae3461861861861861861860820820823a6123155630c8c08c43a31530c30c30c32302325e8c30c30c30c30c30c30c30c30c30c30c3210234ce1048410c54c3048c32302310e58c00353c015bbc62aaab18aab08a8762dd18aab18619081189f4208ac604627cf1a315563230230de8c30c30c3230231ce8c30c30c30c30c30c30c30c30c68d1861861861861861861861861861861861861861861861861861861867368410c54c323230230de4cc00473e3155630c8c08c43a30c30c32302319e8c30c30c30c32302322e8c30c30c30c30c30c30c30c30c30c30c30c30c8408d578410484561043053186182461861918118b73ee0021ef18aab18ac604621d1862b1861861841a30232968c5630c30531861919181186f32e8411584104106b186186182461861908207633d37a3158408cac61860835a30c54c84543b19e8ac00491c01ee780a1378c555561158c08cac62a1d903422aac22b08207684104306b460465fd0822b08208298c3230c0ecb1a3158c30c14d18a87646c00265e1155611584103b460463ad08a98619186186184192f46186186184da30c30c30c30c30c30c30c8c143b37e8c5630c30c3083461861861861668c143b462a1da8b00103f84561040ecac6190821860d633d18a9861861861871a30c30c30c30c30c3ed18618618618618618618618618618618618618618618609182876d5c2462b1861829a30c30c308346186186186186191811947460a1da3050ec246460461bc00225c00c1bc62b1811958c32302310e8c30c30c3230231ce8c30c30c30c30c32102328e8c30c30c30c30c30c30c30c32104105340e8c30c30c30c30c30c30c30c30c30c30c321b4618618618618618618618618618618618618618618618618618619b5841041048c3158c30c306b42186186184da10430c30c30c30c3ec2082082082082082461861861821660012ce008ade315563230230de8c30c8c08c4fa30c30c8c08c5ba30c30c32302319e8c54c30c30c30c30c8c08cafa31530c30c30c30c30c30c32302337e8c54c30c30c30c30c30c30c30c30c8c08d0fa31530c30c30c30c30c30c30c30c30c30c30c30c3230235be8c54c30c30c30c30c30c30c30c30c30c30c30c30c30c30c8c08d9fa31530c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3230230008bf8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c323023000e8f8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c8c08c004e7c41041041041041048411584104106b42082082084d8c1041041041041041041041041048c30c30c30c30c30c30c30c30c30c323050ed278005eb805aff12315563158c303b462a1d903462b1864604621d186186460462dd1861861861864604645d18a876dbd1862b186186460462dd1861861864604639d18618618618618619181195f460a1da3150ec00249e3158c30c306b461861861068c30c30c30c30cb461861861861861861861918119a7082460a1d841230c8c08c438005b3c618ac6186186184da30c30c30c30c30e3461861861861861862268c30c30c30c30c30c30c315b0820820820820820918618618618618718006f7c20820822b0820820821368410410430c2cd0820820821861861f68410410410430c30c312b4208208208208618618618ad841041041041041041041041048c30c30c30c30c30c30c30c318b001307104121155611584104106b4604646d08ac2081da10410c1ac646181d9af422b08208298c30c3230c30c30c26ceda31530c30c30c30c3048c143b31e8c30c30c30c30c30c30c30c30c30c304123050ed3f841048c5558c8c08c37a30c30c32302319e8c30c30c30c30c30c30c315b461861861861861861861861861861861861864c6104123158c303b46186186184d8410410484561043053186091861820d664dcb8009fb8028df00d92e048f7c4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece14 : Works 10000000 13500000 3 7 8 0 4 69358967290 :=
  checked 87 0x8c5555631556315545319e8c555563230232b18a8763ad18aaa299fb462aac618ac62a1d8b7462b1861829a30c30c30c8c08c73a3150ed15a30c5630c30c1ad1861861918118cf46186186186186460464bd1828768c143b462a1d800463c62aac62a1d8b70012478c5630232b18ac61860a68c30c32302316e8c543b3f68c5630c0ed1861860d68c30c30c3230231ce8c30c30c30c30c30c30c8c08cc7a3150ec0022fe3158c30c14d1861861861859a30c30c30c30c30c8c08ca3a30c30c30c30c30c30c30c8c08cd3848c143b0918a99181189f000c5f8c5630c3053461861861068c30c30c30c2cc20820820820820918618618642181d8ff0008af8c3230232b1861861861859a10454c8c08c5ba5b002a6f8c5630232b18ac61861835a30232368c3158c30c30c20d1861861861861871a30234ae8c5630c0ed1861861841a30c30c30c30c30e3082462a1daeb462b1860768c30c14d1861861861368c30c30c30c30cb0820820919181186f7c68c5630c3053461861835a30c30c30c26d1861861861861861889841041041048c54c32302316e00134f08208ac20820835a10410410426d0820820821859a10410410410c30c3ed08208208208618618618a1841041041041041041230c30c30c30c32302325e001e9f186182082082082082082082082082082461861861861861861861861861861861861861861861861861866a600165f18618618618618618618618618618618618618618618618618618618618618618618618618618618618208208208208208208208208208208208208003b9e3155630c32302313e8c30c30c8c08c67a30c30c30c30c30c30c30c3173082422b0820860d630c30c8c54c8c08c4f9f7000bff00b30f08ac60465611584104306b4604646d08ac20820a68410410c309b1918119df422b0820829a1041041ad08208218613630c323023546845610410534208208210630c30c1048c08d1fa10456104105318618618208246181d9f3422b0820829a10410410426c6186082082082461864604627d8da1045610410410426c6190820820820861861862561041041041041230c30c30c30c30c8c08ca38004e3c208ac2082082106841041041042cc6420820820821861862261041041041041041230c30c30c30c30c30c32302331e0017bf1861861861861861861861861861861861861861820820820820820820820820820820008b7104123230232b186186460462dd18a9861861918118ff4618618618618619181194746186186186186186186186186186186191811a67462a618618618618618618618618618618618618618618618618619082076f3c2082090822b08218298c30c30c1041230c30c108347600352e01651c4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece15 : Works 10000000 13500000 2 1 2 3 8 86835364902 :=
  checked 126 0x8c55556315563150ec5ba3155630c8c08c43a3150ecb3a3155631532302313e8c54c30c3230231ce8c54c30c30c30c8c08c97a3150edf3a315563230230de8c54c30c8c08c67a30c30c30c30c8c08c8ba30c30c30c30c30c30c8c08cbba30c30c30c30c30c30c30c30c3230233de8c54c30c30c30c30c30c30c30c30c30c30c30c30c8408d6fa11584104106b4604646c00593e3230232b18619181189f46186186186460463fd186186186186186186460465dd18a986186186186186186186186191811a1f46186186186186186186186186186186186460469fd18618618618618618618618618618618618618618618618618618618618618642081d80045f8908ac20820a630c8c303b296003d2f18aab1864604621d1861861918118cf46186186186186460464bd1861861861861864604651d1861861861861861861861918119bf46186186186186186186186186186186191811a67462a6186186186186186186186186186186186186191811af7461861861861861861861861861861861861861861861861861861861861861861861918118004a78820820824208a986186186461861861918118e73e600501f18ac6181da30c30c8c08c5ba30c30c30c8c08c73a30c30c30c30c8c08c8ba30c30c30c30c30c3230232be8c30c30c30c30c30c30c30c30c32302340e8c30c30c30c30c30c30c30c30c30c30c30c32302352e8c30c30c30c30c30c30c30c30c30c30c30c30c32302358e8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3230236ae8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32302376e8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32302300088f1041041041041041041041048c30c30c30c30c30c30c1041230c30c30c30c30c30c30c30c8c08cebb8b003cd78c5630c0ed1861860d68c30c30c30c2cd0861861861861871a10c30c30c30c30c3113421861861861861861862868430c30c30c30c30c30c30c318b4218618618618618618618618618dda10c30c30c30c30c30c30c30c30c31d3420861861861861861861861861861864068410410430c30c30c30c30c30c30c30c30c30c30c32ab420820820820821861861861861861861861861861861861861861867068410410410410430c30c30c30c30c30c30c30c30c30c30c30c30c30c30cecc2082082082082082082082082082082082082082082082082082082461861861861861861861861861861861861861861861861861861861860820820820820008e700808e2082082422b081195841045610410410410b34604664d08ac2081da104104108342082082082166323023516845610410534208208210684104104109b420820820821865a10410410410c30c30c4ad08208208218618618618a1a3023000c4f84561040ed0820820d68410410420d0820820821368410410410430c38d0820820820861861862561048c08c002bfe104561041053420820835a1041041083420820820821668410410410430c30c44c20820918118004d3c22b08207684104106b42082082084da10410410430b342082082082186187da10410410430c30c30c3143082082091811800627c22b0820820d68410410420d0820820820859a10410410410c30e342082082186186187da10410410410c30c30c30c56c2082082091861829800717c20820822b0820820821368410410430c2cd0820820821861861f68410410410430c30c312b4208208208208618618618ad841041041041230c30c30c8c08c73800807c208ac20820835a10410410410c32d0820820820821861f68410410410410430c312b4208208208208218618618ada10410410410430c30c30c3173082082082082082461861861861861918119470013a784561040ed0820820d684104104109b082082082082082082082082461861861861861861861861918119d7000aef8456104105342082082084d841041041041041041041041041230c30c30c30c30c30c30c30c30c30c32302349e00168f18a98618608208208208208208208208208208208208208208246186186186186186186186186186186186186186186186186186186191811be7000e971041041041041048c5558c30c32302316e8c54c30c30c32302322e8c30c30c30c32302322e8c30c30c30c30c30c8c08cafa30c30c30c30c30c30c32302331e8c30c30c30c30c30c30c30c30c8c08cf7a30c30c30c30c30c30c30c30c30c30c30c3230234fe8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c8c08db7a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3230230008bf8c54c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c84103b000e2f8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c84104106b0010cf1041041041041041041041041048c3158c30c30c20d1861861861859a30c30c30c30c30c3ed1861861861861861862568c30c30c30c30c30c30c50d18618618618618618618618b9a30c30c30c30c30c30c30c30c30c32302343e8c30c30c30c30c30c30c30c30c30c30c30c30c8c08d57a30c30c30c30c30c30c30c30c30c30c30c30c30c3230235be8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32302364e8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3230236ae8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32302300082f8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3230230008ef8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c323023000a6f8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c323023000bef8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c323023000d6f8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32302300106f104104104104104104104104104104104104104104104104104121045610410534208208210684104104109b420820820820820822268410410410410410410450d08208208208208208208208b9a10410410410410410410410c31a34208208208208208208208208618618f5a10410410410410410410410430c30c3203420820820820820820820820821861861861925a10410410410410410410410410430c30c30c30c9ec20820820820820820820820820820820820820820820820820820820820820820820820820820824618618618618618618618618618208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208200124700806e02f67c0850b81a1a7 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece16 : Works 10000000 13500000 2 1 2 2 4 156194332192 :=
  combine 69358967290 86835364902 (by decide) (by decide) piece14 piece15 (by decide)

private theorem piece17 : Works 10000000 13500000 2 1 2 1 2 247005522959 :=
  combine 90811190767 156194332192 (by decide) (by decide) piece13 piece16 (by decide)

private theorem piece18 : Works 10000000 13500000 2 1 2 0 1 249251467674 :=
  combine 2245944715 247005522959 (by decide) (by decide) piece12 piece17 (by decide)

private theorem block8 (k : ℕ) (hl : 10000000 ≤ k) (hu : 13500000 ≠ 0 → k ≤ 13500000) :
    rho k ≤ 24945/100000 :=
  from_tree 10000000 13500000 249251467674 k (by decide) hl hu piece18 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece19 : Works 13500000 26000000 3 1 2 0 1 2285862872 :=
  checked 80 0x108aaaaaaaab18aaaaaaac62aaaaac62aaaaa9064bcf9a115555555845555558c555546b22e8c5555558c5555631554531ce8c555563155453422aaab18aaa298e73eeecd18aaaaab18aaaa8d68c5555631556315545319e84555561155551ac7fa8b422aaaaac22aaab08aab18a8762dd08aaaa8d677d18aaaaab18aaaac62aac62aa8a633cb1a0f00098700239e0077be1155555558c5555558c5555631554531ce64d08aaaac22aac62a1d8b72b08aaaac22aac208ac2081d8b7422b1860768c08c75a47462aac62b1860768c08c75a3150ece58004cfc62aaab18aab18a8762dd18aab18ac604621d1862b1861829a30232368c55584543b16ec9d18aaaac22aac22b0811887206845558c56302310e8455514cbfb3f001007003b9f18aaaaab18aaaac22aa8a639d08aaaac6420465610456102313e53d08aab08ac2081da30231d68c543b396f5d18aaaac62aac22a1d8b7462aac618642081d8b7422b0820768408c75a47462aac6460461bd1861861864604639d18618618618618618618618618d1848411530c3230c0ec7f800507c22aac208ac604627d08ac20820a63230232368456104105318619186182997b461862b18a87633c0027dc00e6fc62aac6191811958c543b2068c5630c0ed1861860d68c30c30c30c8c08c7fa30c30c30c30c30c3230232be8c543b00088f8c5630c0ed1861861841a30c30c30c30b3461861861861861864604657d1828768c143b091908207621c0029fe3158c303b46186186184da30c30c30c30c30e34618618618618618618618ada30c30c30c30c30c30c30c30c3230233de1041041230c30c3083000e5f8411584104104109b420820820820821c68410410410410410fb420820820820820820822861041041041041041041041041041048c30c30c30c30c30c30c30c30c30c31eb00114f8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410410410410410410410410410410410410006cbc22aac208ac204627d0822a61918618298ff461861861861865a30c30c30c30c30c30c1143082462b18619181189f4618618618619181191746186186186186186186186420466fc20908208a986082461860a651c002e5c00af7805d678455556115563150ec5ba115563158c08c43a3150ecb3a3155611584103b1918119034208ac20820a630c8c08ca5a3158c303b462a1d90300083f84555845610410534604640d08a9861918118cf422b08207684104106b186186461860a683d08ac20820a630c30c3041230c30c30c3210231fea1d18ac61918118874618618618619081191746460461bd61800a4bc6420820a65630c30c3083461861861861861862268c54c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304136b082091862b1861861841a30c30c30c30b3082460a1d8410410484561040ec618608646186186084d9db0009d7002eff18aaaac62aac62b0811887422b0820768c08c75a17462aac61908207627d1861861861861871a11584103b1864604646db5a30c5630c30c32302319e8c30c30c30c32302322e8c30c30c30c30c30c30c30c30c30c30c3230234ce1041048454c30c30c3048c30c30c30c10cb3ae001def18aab18ac6181da30231d68c3158c30c14c6462a1d94b422b08208298c30c3041048c30c30c30430cb4a6845558c8c08c37a30c3043083462b1861861841a3230230de5fd9f8008bf802e5700d64e03ca9e315555563155558c55514c73a3155558c5558c56302310e8c55514cbfa3155558455514c73b23462aaab18aab18ac604621d18a87659d18aab08ac2181d8c8c08c81a3158430c14c6191811933462aac22a1d8b777684555845610c0ed18118eb422b0820860d630c8c08ca5a11584104106b18618246181d993422b0820820d630c30c3041048c30c30c30c2cd35a3155630c8c08c43a30c30c30c30c30e3422a64604627d6b800a2bc62aaab18aab18a99181189f4208ac604627cf1a315563230230de8c30c32102316e8c30c30c30c30c30c30c30c318b4208a98646181d8e700091f8455584543b422a64604627d08ac20860a63048c303b2968c5558456302310e40c0020fc00bd7803927845558c543b2b08aab08ac204621d08208a9918118cf462b181188755684555841158408c4fa11530c8c08c5ba104561041041ac61864618618359c3462b1861860d68c08c8d80052bc22b0811958411532102316e845610410531861918618618419ab461861861861821c68c30c30c30c30c30c30c30410468d18ac6181da30c30c30c30b3082422a1da0f0010c7845558454c84104106b1ce8c30c30c20d18618618618618618618a1a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30413b3082462b1861829a30c30c30c30b346186186186186187d841041230c30c1add5800b5bc618ac61860a68410c30c309b420861861861865a10430c30c30c30c30c4ad08618618618618618618a1a10410c30c30c30c30c30c30c31a3420820821861861861861861861861864068410410410c30c30c30c30c30c30c30c30c324b4208208208618618618618618618618618618618619558410410410410410410410410410410410410410410410410400467f18ac62a1d958c3158c30c14d18618618618619181192f462a1da8b462b1861861841a30c30c30c26d1861861861861861861861918119bf091908207621c0022de3158c30c306b461861861861865a30c30c30c30c30c311308208208246186186084d800453c22b0820829a10410410430b3420820820821861c61041041041041041041048c30c30c30c30c30c304315b000ae71211584103b420465610454c32302319e8c30c3230c30531ce8411584104106b186186191861861861918118ff50e8c54c30c30c30c30c104115b0918aab19181186f46186186184da30c30c30c30c30c30c30c56c2462b18607610c121153048c303b19e77c002a9c00d03804017013fcf18aaaaab08aaaac22b0811958c543b2068c5558c543b16e9dd08aaaac22aac22b08118872068c84103b2b1861829a11584303b19181190348e845558c30c306b461861861861865a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c1383420862a618246460461bca58006fbc62aac618ac604627d18618a986462a1d8ff422b18607630c3048c30c14cbda115563153041ad18a89181189f35e0016fe008b9e3155558c5558c56302310e8c30c32302316e8456102310ea4d18aab18a99181189f46186186186460463fd1861861861861861861861861861861901a11532302313e0014df1862b1864604621d1861861918118cf46186186186186186191811977461861861861861861861861918119d70820908ac20820a630c3230c30c1acc980079fc618ac61861835a30c30c30c30c32d18618618618618618618a1a30c30c30c30c30c30c30c30c3230233de8c30c30c30c30c30c30c30c30c30c30c3230234ce1041041041231530c30c30c30c8c30c30c30c30c30fb43e002b7e2422aac20822b08118b7420822a61918118e74208ac20820a630c30c8c30c306b38684561040ed0820820d630c30c1230c30c30c30b350e8c30c30c30c30c30c30c30c10410474c20918aab18a9861908118cf462a6186186186187d841048c3158c30c30c20c61820908a982191861820d645d4f80057f801dc700acef18aaaaab08aaaac22aac62a1d8b72968c5558c563150ec4fa3158c32302310e8c30c30c8c08c67a1150ed23a3158c30c14d1861861861918118ff461861861861861861864604663c2422b0820763230c0ec8d8004f3c22b0811958411532302316e8454c30c8c30c306b22e8c5630c30c1ad08ac604621cbf800467801b2f8c5630232b1862b1861860d6123150ecb1a3158c30c30c20d186186186185984123230230dea2d0822b08208618418c3041041041230c30c30c26d41a1045610410534208208210630c30c1041041041041230c30c30c30c30c30c30c317300089f123158408cac61861861068c30c30c30c30c38c2082462b1861829841041048411530c3048c30c106b28ea7c002b3c0120bc62aaab18aab18a8762dd18aab18ac604621d18ac618618358c8c08c99a1158430c306b1861919081186f35e8c5558c30c306b422a24604627cd780060fc208ac2046561158410414c64604646d0822a618646181d8ff420822a6186186461861861918118e73e68c30c30c30c30410444c2461862b1861861864604639d1861861861861864604651c2082422a6186082191860820d657c0025dc00ba7c22aaab08aab18a8762dd08aab08a99181189f4208a986461860a63fd18ac61861835a3150ec99b9f422aac642081d88746186186184da31530c30c30c30c30431430918618a98618209182191861820d639cf9800567c62aaab18aab186076845448c08c4f97f462b1860768c30c30c8408c67a30c30c30c30c30c3044ac24208a9861824618608359470008e78c5558c5630c0ed08a87640d18ac6181d8410c8c304106b2f68454c8c08cac60864618608358e7422aac6081da3158c303b42420461bc9ba1700080f001e0e0075dc019e7805be701425e048b9c103e3831eff (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece20 : Works 13500000 26000000 3 3 4 0 2 90844439269 :=
  checked 121 0x2315555563155558c555546b1fe8c555563155558c55514c73a3155551ad07a315555563155558c55514c73a3155630c8c08cac62a1d903462b18619181189f46186186186191811917422a1daa7422aac22b0811887422b18118873660018af08aaaac22aac208ac204627d18ac604621ce5a315563158c08c43a3150ecb3bef00185f8c55556315563158c30c14d1811903462aa8a67ed18aab18ac604621d18ac61861835a30c30c30c26d18a8767dd18ac6181da30c30c308346186186186186187d84123158c08c43b4f4646046561158408c43937000ff78c5558c5630c30534604640d18ac6181da30c30c1ad1861861861861871a30235168c5630c30c1ad1861861861361041048c543b4ae841158410410c20d0820820861859841041041041230c30c8408c5bb7b4208ac20820835a10410410410432c6182082082082082082461861861861861c600107f18a991811958c54c30c30c30cb46186186186186187da10411530c8c08c73bdf0025af8c555845630c0ed18118eb462b1861829a10430c30c26d18119c74218ac208618610630412302332684561040ed0820860d63041041230c0ed07a104561041041ad0820820841a10410410410432c6182082082082461861864604633c0022be1045610410410426c6186082082082082082091861861861861861861908207669c0021be30c30c1041041041041041041048c30c30c30c30c30c30c30c30c30c30c30c30c30c30cb0c00253c48c5558c32302310e8c54c30c30c30c84103b28e8c30c30c30c30c30c30c30c30c30c30c30c8cc2090822b08208298c30c3230c8408c439df000e0f00740f18aaaac22aac22b1811887206841155630c30c1ad0822a6460462dcefa315563230230de8c30c30c30c2cd18618618618618618618618618d1a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30ce6d0822a61861919181186f29600232f18aab1864604621d1861861918118cf4618618618619181191746186186186186186186186186186186186186193d841048411584104106b186186082091861861841a3b0011178c5558c56302310e8c3158c30c30c20d181194b462b1861829a30c30c30c30c32c2091860768fd08ac6181da30c30c1ac6082082091861860841a6f422aac22a61835a30c30c1ad1862b1861860d68c543b296bbc00547c0208f80b8af84555561155611584103b420463ad18a87672d08aab08ac204621d08ac20820a68408c81a104561041041ac6191811963462a1d80041fc22aac208ac204627d0822b0820820841a102329684561041041ac619181194b4208ac208208358c30c32302332684561040ed08208208213630c30c3230c0ed1fa3158c30c14d18a87646c004b5e1158408cac208ac20820821068408ca5a10411530c8c08c73a104561041041ac6186460465ed08208ac208208210630c30c3230c30c308347684561041041ac61861861824618618618616694d18618618618618208208208b9a3158c30c30c20d1861861864604639c2422a1da73001bbf845558410456102316e84561041041ac6420464cd08ac2081da1041041ac61918607671d0822b0820829a10410410426c6186461861835a6f420822b08208208418c30c30c1230c30c30c30c32d4da10454c30c30c30c1041143461861861861861861861861861861861861860820820820985848c5630c3053461861861068c30c30c30c30c32302328e8c30c30c30c30c30c30c32302334e1048454c84103b16e0016ce00a4fe3158c08cac619181188746186186190820820841947461861861861861862268c30c30c30c30c30c30c30c30c68d1861861861861861861861861861861864368c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304136b082082091862b1861860d68c30c30c309b46186186186186187da30c30c30c30c30c30c31430820820820820824618618618616600181e0093be315563230230de8c30c8c08c4fa30c30c8c08c5ba30c30c32302319e8c54c30c30c30c30c8c08cafa31530c30c30c30c30c30c32302337e8c54c30c30c30c30c30c30c30c30c8c08d0fa31530c30c30c30c30c30c30c30c30c30c30c30c3230235be8c54c30c30c30c30c30c30c30c30c30c30c30c30c30c30c8c08d9fa31530c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3230230008bf8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c321023000e8f8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c8410414c004ffc410410410410410484104561041041ad0820820820859a10410410410410e3420820820820820820822861041041041041041041041041041041041048c30c30c30c30c30c30c30c30c30410480c0045fc030838918aab18ac6460461bd18a8764dd18ac6191811887461861918118b746186186186191811917462a1db6f4618ac61861918118b7461861861918118e7461861861861861864604657d186186186186186186186186186186186191811a7f462a1d8006d7c62b1861860d68c30c30c20d1861861861861968c30c30c30c30c30c30c32302334e8c30c30c30c30c30c30c30c30c30c32302346e8c30c30c30c30c30c30c30c30c30c30c30c30c32302358e8c143b082461908208298b70016078c3158c30c30c309b461861861861861c68c30c30c30c30c30c44d1861861861861861861862b68c30c30c30c30c30c30c30c30c31bb082082082082082461861861861861c600230f0822b0821861861859a10410c30c30c30e3420820861861861862268410410c30c30c30c30c315b4208208618618618618618618c5841041041041041041041041041230c30c30c30c30c30c30c30c62c00509c4104845610232b08ac2081da10231d6841158410410420c64604658d08208a9861864604645d08ac208208358c30c30c8c303b35684561041041ad08208208418c30c30c1048c30c30c8c08c67b1b422b08207684104106b186186182082082461861861861861861861918119a77e68c30c30c30c30c30c30c3041041041041048cc2082462aac6460461bd1861861861368c30c30c30c30c30c30c315b461861861861861861861861861861861861864c6104123158c303b46186186184da30c30c30c30c30c30c32302331e8c143b0820908208a986082191860820d65dc002b3c00bc78038ef0121de0602fc4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece21 : Works 13500000 26000000 3 7 8 0 4 69404371142 :=
  checked 87 0x8c5555631556315545319e8c555563230232b18a8763ad08aaa299fb462aac618ac62a1d8b7462b1864604621d1861861864604639d18a87697d1862b1861860d68c30c30c8c08c67a30c30c30c30c32302325e8c30c30c30c30c30c30c30c30c30c8c08d0f8484543b000bf7845558456302310e40c0059de3158c08cac62b1861829a30c30c8c08c5ba3150ecfda3158c303b461861835a30c30c30c8c08c73a30c30c30c30c30c30c32302331e8c543b0008bf8c5630c3053461861861861668c30c30c30c30c32302328e8c30c30c30c30c30c30c32302334e8c30c30c30c30c30c30c30c30c30c30c3230234ce1048c54c8410414c6780088bc62b1861829a30c30c3083461861861861668c30c30c30c30c30c30c50d1861861861861861861862b61041041041048c30c30c30c2cc00365e30c8410414cac61861861861668430c54c8c08c67aa300349f8c5630232b18ac61861835a30232368c3158c30c30c20d1861861861861871a30234ae8c5630c0ed1861861841a30c30c30c30c30e3461861861861861861862868c30c30c30c30c30c30c30c30c31bb462a1d80060bc62b1860768c30c14d1861861861368c30c30c30c30cb4618618618618618618618ad84104123230230de00153f18ac61860a68c30c306b46186186184da30c30c30c30c30c31134618618618618618618618ad841041041231530c8c08c5b80063fc22b0820829a1041041083420820821861865a10410410c30c30e3420820820861861861895841041041041041041041048c30c30c30c30c30fb000e878410456104104108342082082084da10410410410410e342082082082082082226841041041041041041041045cd0820820820820820820820823161041041041041041041041041041041048c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30cd4c0067fe30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041041041041041041041041041041041041041041041041000773c62aac618642081d8b746186186184da30c30c30c30c30c30c30c317346186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186000ca7123158c30c306b46186186184d841048c54c306b4de0033be02087e3158c08cac62b1861860d68c08c8da3158c30c14d1861861861368c30c30c30c30cb46046aed18ac61860a68c30c306b46186186184d841048c08d51a3158c30c14d0861861861368410c30c30c30cb082082091811b33422b1860768410c30c20d0820821861861861f68410430c30c30c30c44c20820820919181186f0009a784561041053420820820861668410410410c30c38d0820820821861861862561041041041041230c32302313e00164f08208ac20820835a1041041041041043ed0820820820820820822568410410410410410410450c20820820820820820820820918a98618618618619181195f000fd784561040ed0820820841a10410410410b3420820820820820820895a10410410410410410410456c20820820820820820820820820918618618618618618619181198f0010cf8c30c30c30c304104104104104104104104104104104104104104104104104104104100045b88209191811958c30c32302316e8c54c30c30c8c08c7fa30c30c30c30c30c8408ca3a30c30c30c30c30c30c30c30c30c30c30c3233462a6186186186186186186186186186186186186186186186186186706104104845630c0ed08218618418c1041041041230c30c308356e00351e01cd3c4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece22 : Works 13500000 26000000 3 15 16 0 8 39847533962 :=
  checked 94 0x8c55556315563150ec5ba3155630c8c08c43a1158408c439b3462aac62a64604627d18a98618642081d8ff462a6186186186420820a657d08ac20820a684104106b4204665c002c5e315563230230de8c54c30c8c08c67a30c30c30c30c8408c8ba30c30c30c30c30c30c8410414cd3a30c30c30c30c30c30c30c30c30c6ed18a9861861861861861861861861861861861861865568410454c30c32302322e002baf191811958c30c8c08c4fa30c30c30c3230231fe8c30c30c30c30c30c3210232ee8c54c30c30c30c30c30c30c30c30c84104106b4ce8c30c30c30c30c30c30c30c30c30c30c30c324b461861861861861861861861861861861861861861861861861861861861861860008271211584103b4208208210630c30c3230c0ed13800fefc62aac6191811887461861864604633d18618618618619181192f4618618618618619181194746186186186186186186186460466fd1861861861861861861861861861861864604699d18a98618618618618618618618618618618618618646046bdd1861861861861861861861861861861861861861861861861861861861861861861864604600129e20820820908208ac208208358c30c3041041041230c30c30c8c08c73aff002a278c5630c0ed186186460462dd1861861864604639d1861861861864604645d18618618618618619181195f46186186186186186186186186191811a0746186186186186186186186186186186186191811a9746186186186186186186186186186186186186191811ac746186186186186186186186186186186186186186186186191811b5746186186186186186186186186186186186186186186186186186191811bb746186186186186186186186186186186186186186186186186186186186186191811800447c61861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861918118006b78820820820820820820820918618618208208208208208246186186186186186186186190820767bdd180257bc62b1860768c30c306b461861861861668c30c30c30c30c38d1861861861861861889a30c30c30c30c30c30c31434618618618618618618618618c5a30c30c30c30c30c30c30c30c30c6ed18618618618618618618618618618e9a30c30c30c30c30c30c30c30c30c30c3203461861861861861861861861861861861861861861955a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3383461861861861861861861861861861861861861861861861861861861867668c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c300042bc61861861861861861861861861861861861861861861861861861861861861861861861800245c41041041041041041041041041041041041041041041041041048c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041041040011ce014adc4104104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece23 : Works 13500000 26000000 2 1 2 4 16 47035785173 :=
  checked 154 0x118ac6046561158c30c14d1861861861859a30233be8c5610c3053461861861068c30c30c30c2cd0820861861861861862568c08defa1158410c14d0861860d68c30c30c20d0861861861859a10410c30c30c30c31130824604600122f08ac2181da10c3053461861835a30c30c3083420861861861865a10410430c30c30c30c314308209181180054fc22b0861829a10430c3083420821861861668410410c30c30c38d0820821861861861889841041048c08c002a5e1045610410410c26d0820820820861871a10410410430c30c3ed08208208208618618618a1a10410410410430c30c30c3173082082082091811800743c22b0820820d68410410410410c38d0820820820861861889a10410410410430c30c31434208208208208218618618618c5841041041041048c30c14c003c5e1158410414d0820820821368410410410410cb420820820820820822268410410410410410410450c2082082082082082082091861861864604639c003bbe104561041041ad0820820820859a10410410410432d0820820820820821f68410410410410410444d0820820820820820820822b684104104104104104104104118b082082082082082082082082082091861861861861864604651c005c3e1158410414d0820820841a10410410410b3420820820820865a1041041041041043ed08208208208208208208a1a10410410410410410410410462d0820820820820820820820820823761041041041041041041041041041041230c30c30c30c30c30c30c30c8c08ceb800d53c22b0820768410414d0820820d684104104109b420820820821668410410410410410444d08208208208208208208a1a10410410410410410410410462d0820820820820820820820820823768410410410410410410410410410411eb082082082082082082082082082082082461861861861861861861861861861864604693c00815e10456104105308208208208208208208208208208208208208208208208246186186186186186186186186186186186186186186186186186186191811be7000fbf1041041041041048c5558c30c32302316e8c54c30c30c32302322e8c30c30c30c32302322e8c30c30c30c30c30c8c08cafa30c30c30c30c30c30c32302331e8c30c30c30c30c30c30c30c30c8c08cf7a30c30c30c30c30c30c30c30c30c30c30c32104105355e8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c333b461861861861861861861861861861861861861861861861861861861861861860800215e31530c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304104001b2f186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186082082000fd71041041041041041041041041048c3158c30c30c20d1861861861859a30c30c30c30c30c3ed1861861861861861862568c30c30c30c30c30c30c50d18618618618618618618618b9a30c30c30c30c30c30c30c30c30c32302343e8c30c30c30c30c30c30c30c30c30c30c30c30c8c08d57a30c30c30c30c30c30c30c30c30c30c30c30c30c3230235be8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32302364e8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3230236ae8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32302300082f8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3230230008ef8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c323023000a6f8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c323023000bef8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c323023000d6f8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32302300106f8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c8c08c004ffe30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32302300163f104104104104104104104104104104104104104104104104121158410414d0820820841a10410410410432d0820820820820871a1041041041041041113420820820820820820895a10410410410410410410411734208208208208208208208208208dda1041041041041041041041041041047ad08208208208208208208208208208208243684104104104104104104104104104104104124b420820820820820820820820820820820820824c684104104104104104104104104104104104104104a4d0820820820820820820820820820820820820820820961a104104104104104104104104104104104104104104104104c2d08208208208208208208208208208208208208208208208208209a9a10410410410410410410410410410410410410410410410410410413834208208208208208208208208208208208208208208208208208208209cda1041041041041041041041041041041041041041041041041041041041041041000413c2082082082082082082082082082082082082082082082082082082082082082082080022dc41041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041048410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400248e01fa3c0939b8171af (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece24 : Works 13500000 26000000 2 1 2 3 8 86883319135 :=
  combine 39847533962 47035785173 (by decide) (by decide) piece22 piece23 (by decide)

private theorem piece25 : Works 13500000 26000000 2 1 2 2 4 156287690277 :=
  combine 69404371142 86883319135 (by decide) (by decide) piece21 piece24 (by decide)

private theorem piece26 : Works 13500000 26000000 2 1 2 1 2 247132129546 :=
  combine 90844439269 156287690277 (by decide) (by decide) piece20 piece25 (by decide)

private theorem piece27 : Works 13500000 26000000 2 1 2 0 1 249417992418 :=
  combine 2285862872 247132129546 (by decide) (by decide) piece19 piece26 (by decide)

private theorem block9 (k : ℕ) (hl : 13500000 ≤ k) (hu : 26000000 ≠ 0 → k ≤ 26000000) :
    rho k ≤ 24945/100000 :=
  from_tree 13500000 26000000 249417992418 k (by decide) hl hu piece27 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece28 : Works 26000000 52000000 5 1 2 0 1 1380616 :=
  checked 12 0x8c5555555558455555556115555563155551ac8ba31555556315555548325eccd18aaaaaaac62aaaaac62aaaa35917462aaaaac62aaab18aaa298e7462aaab08aaaa8d684555563155453422aaaa3597b54600117f18aaaaab08aaaaaa41a315555563155558455584543b16e52d08aaaac22aac62a1d8b7462aaaa359df7fe8c5555558c55556315563150ec5ba3155551acefa315555563155558455556115563150ec5b94b3bea2c0029fc00aef8023b7 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece29 : Works 26000000 52000000 3 1 2 1 3 2248312204 :=
  checked 88 0x231555555584555555845555631554531ce8c555563155551ac7fabb422aaaaac22aaab08aaa298e7422aaab08ac2046563150ec81a315563150ec5ba77422aaab08aab0822b081189f462a1d97f422aac208a9918118b7422b08207630c8c303b2668c5630c0ed18118eb7468c5558c5630c0ed18118eb422aa8a678c003f5e3155558c5558c55514c67a315563158c08c43a30c5630c3053422a1d933422aac22b1811887206e2d08aaaac646046563158c08c43937462aac62b1811887462aa8a65fdb98008b3802b07845555558455556115563150ec5b94b422aac62a1d95845558c84303b10e845630c0ed18118eb42e8c5558c5630c0ed18118eb462a1d9cb000a078455556115561158c08c439034208aab1861860d68431532302316e77d18aab19181186f461861861861668c30c30c30c30c30c30c30c30c68d1861861861861861861861861861861861861861861861861861861861867968411530c30c8c8c08c3794b0011f78c5558c3158c08c4fa3158c30c14c64604646d08ac208218358c3041230c8408c439df462a642046563210230de53c002efc0132bc62aaab18646046563150ec81a315563230230de8c30c8c08c4fa30c30c30c3230231fe8c30c30c30c30c30c8c08cafa10456102313e0014af18ac6460461bd186186460462dd1861861864604639d18618618618618619181195f4618618618618618618618618618618618618646046abd18618618618618618618618618618618618618618618618618618618642046f9c2422a618646181d8e70018b78c5630c0ed1861861918118cf46186186186191811917461861861861861861864604663d1861861861861861861861861918119ef46186186186186186186186186186186186186186191811af7082082422b08208298c30c3230c30c308338600304f1862b1861861861368c30c30c30c30c38d1861861861861861f68c30c30c30c30c30c30c50d18618618618618618618618b9a30c30c30c30c30c30c30c30c30c31d30820820820820820820820820824618618618618618618618618208208f5800c0fc61861861820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800365e1155611584103b420463ad08ac20820a684104106b1918119af422b08208298c30c8c08ca5a11584104106b1861861918618299c3422b08207684104106b186186182091861861861864604645d8da30c30c30c30c1041041143082462aac62a61918118b746186186186190820764bd186186186186186186186186316104845610c30c1ac61860918608299ab000c8700486e0231de3155558c5558c543b16e8c5558c56302310e8c543b2ce8c5558c5630c0ed1861861861368c08cd7a30c5630c3053082462a1d963462aac62b1811887422b081188736600164f18aab18ac61860a68c08c81a3158c30c30c20c2091811963462b1860768c30c306b182082462a64604627d2da11584104106b18618618208208209186186186186196b2d18aab1861829a30c30c30c30c30e34208a9864604633d69800b7fc22b081195845610410534204640d0822a61908118cf4208ac208208210630c3230c30533868410454c30c30c8c30c30c20cc7a30c30c30c30c1041113462a618618618618618618618618618618618618618618608208209b5841048c3158c30c30c20d1861861861859a30c30c30c30c30c8c08ca3a30c30c30c30c30c30c30c30c30c30c32302349e8c143b082082090822b08208298c30c30c1041230c30c10c26d2980091b8029e78455556115561150ec5ba1158408cac22a642181d8b7462b1860768c08c75a93422aac22b08207627d1861829a30c30c30c30c10e3462b1860763048c543b266ffd191811958c30c30c8c08c67a31530c30c30c32302325e8c30c30c30c30c30c30c30c30c30c30c30c8cc20820908ac20820a630c30c3041041048c30c30c30430cb53600215f18aab18ac6181da3150ec81a30c5630c30534618618618619081191746420461bd53a3158c30c14d1861861861361041041048c30c30c30c10cb5fe8455584561040ed18118eb4208a9864604633d186182091861861861861965dd18ac6186182106845448408c4f9af000baf00369e00f6fc049238155cf8c5555558c555561155551ac7fa3155558c5558c56302310e8455514cbfa115555845558c543b16e52dc3a3155558c5558c56302310e8c55514cbfa315563158c303b461861861068c08ccba3158c30c14d186186186186196123150ed13a315561158c08c43903000b1f8c5558c5630c0ed18118eb462b1861860d68c30c30c309b0918a87683d18ac6186183584104123230230de71d0822b0820820d630c1041041041048c30c30c30c2cd59a3155630c3053462a6186186186187da1153048c08c5bad30016cf8455584543b2b08aab08a9860d68411532302316e71d18aab1860768c30c30c20d1861861861861861861861823168454c3048c303b1ce00109f18aab18a8768c5630c30534604640d18ac61860a68c30c30c20c6462b0811887456845558454414d18ac604621cbf8005df801aef00862f08aaaac22aac22b1811887462a1d967462aac218ac604627d08ac20820a630c8c08c99a3158c08c43b27422b1811958454c8c08c4fa11584103b420820a630c32302335e8410454c30c30c1048c30c8c08c4f9db462b18619181189f462a1d967000da7845558456102310e84561040ed0820820d68408cbfa11584104106b186191811963422b0820820d630c30c8c08cbda11584103b4208208210630c30c3048c30c30c20d43a11584104106b186186186082091861861861861864604651d8ba30c30c30c30c30c30410410411a3462b1860768c30c30c3230231ce8c30c30c30c30c30c30c32302334e1210454c8c08c5b8004778024cf845558456102310e8411584104106b420464cd08ac20820a630c8c08c99a10411530c30c8c30c306b2be8411584104106b1861861918618618613688d18618618618618608208a1a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410413b3082462b1861829a30c30c30c8c08c73a30c30c30c30c32302325e1041048454c30c1230c30c1ac978004d780246f8c3158c30c14d1861861861368c30c30c30c30cb461861861861861861895a30c30c30c30c30c30c3143461861861861861861861861863468c30c30c30c30c30c30c30c30c30c30c80d1861861861861861861861861861861861864968c30c30c30c30c30c30c30c30c30c30c30c30c30c32ab461861861861861861861861861861861861861861861861866468c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30cd4d1861861861861861861861861861861861861861861861861861861861861861861861800239e30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c0013ae208208208208208208208208208208208208208208200442f8c5558c543b2b18ac60465630c8c08c43a30c30c30c30c32302325e8456102310ed5d18aab186186460462dd1861861918118cf46186186186186186186186420466fc2461918607627c00279e3158c30c306b46186186186460463fd1861861861861864604651d1861861861861861861861918119bf082082091861861918618618613651c0039be3158c30c14d1861861861859a30c30c30c30c30e3461861861861861861895a30c30c30c30c30c30c30c30c31a30820820820820820824618618618618618618208ad8008638908aab18ac6181da30231d68454c30c8c08c67a11584103b4208208358c3041230c8c08c43a43422b0820820d630c30c3041041230c30c30c30c32d4da104561041041ac6186186082082082090384845558454c306b46186186084da30c30c30c30c30c30c10456c2462b1860768c30c30c8c08c67841211584103b1821918607652d9d8006ab8021b700acce03fe1e115555561155558455584543b16e8c55514ce3a115555845558c543b16e845558456102310e8454c8c08c4fa3150ed17a31556115545319e00126f08aab18a876561155611532302313e8c56302310e72d0822b08119584561041053191860764cd0822a61861859a3158c303b461861861068c543b35e00131f08aab08ac20820a68c08c81a30c30c1ad1861861861861968c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c104e0d18618a8820918607645c003f9e3155630c56302313e8c30c5630c30c30c30b346186186186186460464bd08a876c0d18ac6181da30c30c30c30b3082091860829a3f422aac22a64604627d0822a61861368c5630c3053462a1d91b6460027ee00d41e1155558c5558c56302310e8c30c30c20d08ac2081d8c8c08c81adb462aac62a64604627d1861861861861968c54c30c30c30c30c30c30c30c30c30c321b4208a9861918118e7000ac78c8c08cac6191811887462a61861918118e74618618618618618619181197746186186186186186186186190820767bc2082422b0820829a1041041ac61861820918619081189f54600244f191811958c30c8c08c4fa30c30c30c3230231fe8c30c30c30c30c30c3230232ee8c30c30c30c30c30c30c30c30c8c08cf7a30c30c30c30c30c30c30c30c30c30c30c8c08d33a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32302300085f104104104841158410410420c618618608208246186186186186087dafb0021f7121158c08cac208ac20861861068c08ca5a11584103b4208208358c3048c08ce3a11584104106b1861860820918619181189f47e84561041041ad08208208418c30c30c1041048c30c30c3230231ced8d18618618618618608208208208208e984121045558c54c30c309b462a6186186186187da30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10004138824618ac61861861068c30c30c30c32302322e1041211530c10c1231530c10832be00103e005abc017d380785f845555558c555561158c08cac62a1d90332e8c55556315561150ec5ba3155630c8408c43a31530c30c30b3422b082076323023206c2d18aab1864604621d1861861861908207645d1861861861861861861862b61230c3048c303b19e00135f08ac20465611532302313e84561040ec6186460464cd0822a6186182461864604627cc9a3155630c30c1ad08a89181189f35e00195e0082fe3158c543b2b1862b1861860d68c30c30c30c30c8c08c97a3150ed51a3158c30c30c20d1861861861859a30c30c30c30c30c30c30c30c3230233de12321040ec438004a3c618ac61861861068c30c30c30c30c38d1861861861861861862561041041048c30c30c109b00096784561040ed0820820841841041041041041041041041231530c30c30c30c30c30c10c62c0023fc48455584561041053420860a64cd1861861841a30c30c30c30c30e346186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186082000d671048c5630c8c08c43a30c30c30c30c8c08c8ba30c30c30c30c30c30c30c8408cd3841048454c30c10c1230c10c1acaf8005cb80218f008e6f18aaaac62aac22aa8a633d18aab18ac604621d18ac61861835a30c30c30c30b3422a1da0f462b1861860d6104123040ecbda321040ecac61860835a3158c30c306b422a1d93351e001e5f08aab08ac6181da30231d684561043053186460464cd08ac20820a630c3048c303b2f68410456104104108318618608208246186186186166acd08ac2081d8c30c30c3041041048c30c30c30c30c30c30c30c30c11bb7161230c8c08cac6186186190820763fd1861861861861861889841048c5630c30c1ac618208246182191861820d63fd378005e38022978c55556315563150ec5ba115561158c08c43a11530c8c08c5ba11530c3048c30c14c8ba3158c30c8408c4fa11532302313e72c0028be115563230230de8410454c8c303b1ce8c30c30c109b462a61861861861861918687663c2461862b1861861861859841041211530c30c1230c3041aca3b17000f9f8455556115561153041ad18a9908a8762dce3a315563230230de8c30c30c309b461861861861861861895848410454c3043048c304306b2ee0012ef18aab18ac6181da3230230de4dd18ac6181da30c30c32302319e1048454c10c8c30c106b22ec1d08aab18ac6181da30231d684561040ec618246186083597b422b1811958454c10420d18ac6081da1158c303b46460461bc9b9ff6e6001a9e005f1c013ab8045cf00f8de03abfc0d4a382f8af (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece30 : Works 26000000 52000000 3 1 2 0 1 2249692820 :=
  combine 1380616 2248312204 (by decide) (by decide) piece28 piece29 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece31 : Works 26000000 52000000 3 3 4 0 2 90839047709 :=
  checked 121 0x118aaaaaaac62aaaaac22aaaa35917462aaaaac62aaab08aab08a8762dca5a1155558455584543b16e8c55514ce3be7462aaaaac22aaab08aab08a8762dca5a3155558c54c8c08cac22a1d91b462aac62a61918118b7461861861861861c68454c8c08c4fb07422aac6460461bd08208a9918118cf462b1811887526001e6f08aaaac22aac22b0811887462a1d967422aac22a64604627d08ac2081d8c3230232368c56302310ec3d18aab18ac604621d08aaa2997f000db700447f18aaaaab18aab18ac6191811887462a1d94f422aa8a691d18aab18ac604621d18ac61864604627d1861861918118cf462a1da5f462b1860768c30c30c20d18618618618619181192f461861861861861861864604663d18287684561040ec4f800587c22aac642081d8874218ac604627ce5800b5fc62aac62b1861829a3150ec8da3158c303b461861835a30c30c30c30c8c08c8ba3150ed6ba3158c30c306b46186186184da30c30c30c30c30e34618618618618618618628610484543b00093f8c3158c30c30c20d1861861861859a30c30c30c30c30c3ec20820820824618618610600114f1862b1861860d68c30c30c30c30cb46186186186186187da30c30c30c30c30c30c4ac2082082082082082461861861861861c600199f18a990820829958c54c30c30c30cb46186186186186187da30c31530c8c543b1fe00109e00cbde315563158c303b460463ad18ac61860a68c30c30c309b4604671d1862b1861861841a30c30c30c30c30e3461861861861861861895848c543b7b68c5630c0ed1861860d68c30c30c30c30cb461861861861861861895841048c56302310e0011cf1862b1861860d68c30c30c20d1861861861861961041041041041230c30c32102319e00115f08ac2082082106841041041042cd0820820820820871a10410410410410411130820820820820820820820820824618618618618618618618ad80073fc22b0820768410410420d0820820821368410410410410410444c20820820820820820820820820820820918618618618618618618618618618618618618618619618008478908aab18642081d89f462a6186186186187da30c30c30c30c30c30c30c30c30c30c30c32330824618ac61860a61041048c54c106b386001ade0141be115555845610232b0822a6460462dd18ac604621d17a115561158408c43a30c8c303b13e8410454c30c8c30c30c20cafa30c5630c30c30834604652c00263e1155611532104105319e8c30c30c30c2cd18618618618618618618618608d1a31530c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30413b34618ac61861861061041230c0ecd58009a3c62aac619181188746186186184da30c30c30c30c30e346186186186186186186186186186186186186193d84104845610c30534618618358c1041041048c30c30420d4f800887c62aac62b18a87627d1862b186186460462dd18a87665d18ac61860a68c30c30c30c8c08c7f841210454c30835768c5630c0ed1861860d68c30c30c30c30cb461861861861861861895841041230c304308300090f845610232b08a99181189f420822a6191861829917422b08207630c3048c30c30c20cd5a30c5630c32102313e845448c08c4f9e3000d0f0045fe0164bc07dffc62aaab18aab18ac6181da30231d68c543b3968c5558c56302310e8c5630c30534604640d1862b1861860d68c30c30c309b091811a0f462a1d8004cbc62aac618ac604627d1862b1861861841a30232968c5630c30c1ac209181194b4208ac21860a68410430c30c2cc2082091811a574208ac20820861068410410430c2cc208208209186076b3d18aab1864604621d18a87659c00585e1155611584103b420821835a30232fe841158410414d0820820861859848c08d07a11584104106b4208208210630412302341e84561040ed0820820d6841041041042cc608208246046b4d08ac20820a684104104109b18608208208208246186186106c5d08ac208208358c3041041041041041048c30c30c3230231cec5d08ac2081da1041041ad0820820841a10410410426d0820820820820871841041041041041041041230c30c30c30c30c30c30c30c30c8c08d0380072fc62aac61861918118b7461861861918118e7461861861861861861861861861861864204693d19181186f000aa700746f08aab08ac204621d08ac20820835a10410410426d18119df422b08207684104106b4208208208216630c8c08d45a1158410414d0820820841a10410410426c6182091811ad3422b08207684104106b42082082084d8c30c1041230c0ed75a1158410414d08208208213630c3041041041230c30c1ad73a1045610410410426c6182082082082082091861861861918118ff6be8411584104106b420820820821663041041041041041041230c30c30c30c30c3230232be00120f186186186186186186182082082082082082082082082082616123155630c8c08c43a30c30c8c08c5ba30c30c30c30c30c8c08ca3a30c30c30c30c30c30c30c8c08cd3841211584103b18646181d933000d5f00865f08aab08ac204621d0822b0820820d68408c99a104561041041ad08208208418c84103b41e8411584104106b4208208210630c84104106b4ae8411530c30c30c8410c30c30c2ccdfa30c30c30c3041041113461861861861861820820820823468c30c30c30c30c30c30c104104104104121b4618618618618618618618618618618618618208208208208208209b5841041048c3158c30c306b46186186184da30c30c30c30c30c3ed18618618618618618618a1a30c30c30c30c30c30c30c30c30c8c08d03848c143b460a1d84104104121158410414d0820820d630c30c1048c30c30c3210231cebac00577c01d9fc62aac6460461bd18619181189f461861918118b7461861864604633d18a98618618618619181195f462a6186186186186186186460466fd18a986186186186186186186186191811a1f462a6186186186186186186186186186186186186420820a6c3d18a986186186186186186186186186186186186186186190820820841b9f462a61861861861861861861861861861861861861861861861861861861861861800215e31530c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c001caf186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186082001337104104104104104121158410414d0820820821368410410410410cb42082082082082087da1041041041041041044ad0820820820820820820820823168410410410410410410410410410474c2082082082082082082082082082082082082082082461861861861861861861860820820824060035ee01a8dc48c55556315563230230de8c543b29e8c5558c32302310e8c30c32302316e8c54c30c30c30c8c08c97a1150edcfa3230232b186186460462dd1861861864604639d18a986186186186186460465dd18618618618618618618618618618618619082076a5d0822b081189f000f3f8c5558c54c32302316e8c30c32302316e8c30c30c30c8c08c7fa30c30c30c30c30c30c30c8c08cd3a30c30c30c30c30c30c30c30c30c30c8c08d1ba30c30c30c30c30c30c30c30c30c30c30c30c30c8c08d63a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c8c08c00283c4121158410414c6186461860a65ec008c7e30c5630c30c30c26d1861861861861871a30c30c30c30c30c8c08ca3a30c30c30c30c30c30c32302331e8c30c30c30c30c30c30c30c30c8c08cf7a30c30c30c30c30c30c30c30c30c30c30c30c30c30c8c08d7ba30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32302367e1041041041048c30c30c30c1230c30c30c30c30e33ae0042af1862b1861861861859a30c30c30c30c30e3461861861861861862268c30c30c30c30c30c30c315b4618618618618618618618618c5a30c30c30c30c30c30c30c30c30c30c7ad1861861861861861861861861861861861861861865561041041041041041041041048c30c30c30c30c30c304104118b001d97104123158c08cac62b1860768c08c75a30c5630c30c308346186186184da302341e845630c30534218618618616610412302344e845610c0ed0821861861361041041230c0ed1fa1158410414d0820820841a10410410410432c2082082082082091861861918118cf00087f8456104105342082082106841041041042cc2082082082082082082082461861861861861861861862e600150f18618618208208208208208208208208246186186186186186186186186186186186186186186186186199d80057f8820908aab08a990820762dd1861861861368c30c30c30c30c30c30c115b461861861861861861861861861861861860824c6104123158c8c08c37a30c30c32302319e8c30c30c30c30c30c30c84103b34e8c30c30c30c30c30c30c30c30c30c30c30c30c327b0820908ac2081d8c30c1041230c10c8c30c106b1fe95c00483c00faf8051ff01a54e087bdc4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece32 : Works 26000000 52000000 3 7 8 0 4 69386490711 :=
  checked 93 0x118aaaaab18aaaac62aa8a639d18aaaac646046563150ec75a115563150ec5ba5f462aaab191811958c543b1d68c5558c32302310e8c30c30c3230231ce8c543b4ee8c8c08cac61864604627d1861861918118cf46186186186186460464bd186186186186186186186186186191811a1f4618618618618618618618618618618618618618618619082076cfd08208a9918118cf00148f84555841158408c4fa10454c32302319e8c56302310eb0c008d5e315563150ecac62aac6191811887461861918118b7462a1da47462aac6460461bd18619181189f461861861918118e7461861861861861861864604663d08a87600137f18aab1864604621d1861861864604639d1861861861861864604651d1861861861861861861864604669d1861861861861861861861861861861864604699c20908a986461860a639c00491e3158c30c14d1861861841a30c30c30c30b346186186186186186191811977461861861861861861864604663d186186186186186186186186186186191811a4f46186186186186186186186186186186186186186186186186186186191811be7460a1da3050ec2082091861861861859800e23c22b0811958411532102316e845610410534208208358c3230c30533ee8454c30c30c30438d18618ac61861861861668c08cc9800667804e5f8c563150ecac62b18619181189f462a1d9674618ac61861918118b746186186186191811917462a1dad7462b1860768c30c32302316e8c30c30c30c32302322e8c30c30c30c30c30c3230232ee8c30c30c30c30c30c30c30c30c8c08cf7a3150ec0036de3158c303b461860a68c30c30c309b461861861861865a30c30c30c30c30c30c32302331e8c30c30c30c30c30c30c30c30c30c30c8c08d27a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3230236de8c143b460a1da3210230de002fef18ac61860a68c30c306b46186186184da30c30c30c30c30c3113461861861861861861864604663d1861861861861861861861861864604681d186186186186186186186186186186186186186186186186191811b6f460a1da3050ec20918a9861841800c6fc62b1861829a30c30c3083461861861861865a30c30c30c30c30e3461861861861861861895a30c30c30c30c30c30c30c30c31a3461861861861861861861861861861861861925841041041041041041048c30c30c30c30c30fb0016a784561040ed0820820d6841041041042cd0820820820820820889a1041041041041041044ad08208208208208208208208b9a10410410410410410410410462d0820820820820820820820820820823d61041041041041041041041041041041041041041041041041230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304135300212f84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001dcf08ac2046561045610410534204646d08a9861861368c30c30c309b461861861861861861860822e68c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10410400194e2462b1861860d68c30c30c309b082090822a61841a87001cf701634f18ac6046563158c30c306b4604646d18ac61860a68c30c30c309b461861861861865a30235768c5630c3053461861835a30c30c30c26d1861861861861861862568c30c30c30c30c30c30c315b461861861861861861861861861863a68c543b000e8f8c5630c305346186186184da30c30c30c30c32d1861861861861861862568c30c30c30c30c30c30c30c318b461861861861861861861861861863a61048c543b00100f8c5630c0ed1861861841a30c30c30c30c30c3ed1861861861861861889a30c30c30c30c30c30c30c56d1861861861861861861861861861863d61041048c8c08c3780083bc62b1861829a30c30c30c30b3461861861861861c68c30c30c30c30c30c312b461861861861861861861861863468c30c30c30c30c30c30c30c30c30c31eb0820820820918619181189f0012878c30c5630c30c1ad1861861861861861f68c30c30c30c30c30c312b420861861861861861861862e68410c30c30c30c30c30c30c30c31bb0820820820820820820820918a986186186186190820765dc004ffe1158410414d0820820841a10410410410430e342082082082086187da10410410410410430c30c31734208208208208218618618618c5841041041041041041041041041041230c30c30c30c30c30c30c56c00523e1041041041041041041041041041041041041041041041041041041041041041041230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c001eee0062bc41048c8408cac61861908208298e7462a61861861865a30c30c30c30c30c3113461861861861861861861861861861861864668c54c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304e0c20820918ac6181da30c30c3083461861861861668c30c30c30c30c30c312b082082082422a6186091861861841947000af700400e02ca1c4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece33 : Works 26000000 52000000 3 15 16 0 8 39771555440 :=
  checked 140 0x211555584555841158408c4fa1158408c439cb422aac20822b08207633d0822a6190820820d645d0822b0820860d68c08c99be7422aac22b082076321041041aca5a31530c30c30b3462a6186186186187da11584104306b1864604652c0029de315563210230de8c54c30c309b461861861861861c68c30c30c30c30c30c30c50d1861861861861861861861861863768c54c30c30c30c30c30c30c30c30c30c30c30c10412ab422b0820829a10410c30c26c2082091811a2700165f8c8c08cac618642081d8b7461861861861865a30c30c30c30c30c30c3143462a618618618618618618618618618f5a30c30c30c30c30c30c30c30c30c30c30c30492d1861861861861861861861861861861861861861861861861861861861860820800209c4845610410c1ad0820821861361041041048c303b50e003e0f18aab1864604621d1861861918118cf46186186186186460464bd1861861861861864604651d1861861861861861861861918119bf46186186186186186186186186186186190820820d6abd18a9861861861861861861861861861861861861861961a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30004738820820824208ac2082082084da10410410410432c2082082082082082082461861861908118e70008a70059df18aab19181186f461861918118b7462a6186186460463fd1861861861864604645d18618618618618619181195f46186186186186186186186186191811a0746186186186186186186186186186186186191811a9746186186186186186186186186186186186186191811ac746186186186186186186186186186186186186186186186191811b5746186186186186186186186186186186186186186186186186186191811bb746186186186186186186186186186186186186186186186186186186186186191811800447c61861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861918118006b7c618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618646046002c7e2082082082082082082090822b0820820d68410410410410cb42082082082082087da1041041041041041044ac208208208208208208208208208246186186186186186186186186346001f9e01ad9e3158c303b461861835a30c30c30c30b3461861861861861c68c30c30c30c30c30c44d18618618618618618618a1a30c30c30c30c30c30c30c30c62d1861861861861861861861861863768c30c30c30c30c30c30c30c30c30c74d1861861861861861861861861861861901a30c30c30c30c30c30c30c30c30c30c30c30c30c30caad18618618618618618618618618618618618618618618618618618646046edd18618618618618618618618618618618618618618618618618618618646046f9d18618618618618618618618618618618618618618618618618618618618618619181180045fc6186186186186186186186186186186186186186186186186186186186186186186186460460012ff1861861861861861861861861861861861861861861861861861861861861861861861861861861861861918118005afc61861861861861861861861861861861861861861861861861861861861861861861861861861861861861861918118005f7c6186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186191811800747c6186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186191811800897c61861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861918118009b788208208208208208208208208208208208208208208246186186186186186186082082082082082082082082082082082082082082082082091861861861861861861861861861861861861861861861861861861861861861861861860009170024fe02abbc4104104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece34 : Works 26000000 52000000 2 1 2 4 16 46987052264 :=
  checked 154 0x23158c08cac62b1861829a30c30c30c30b34604677d18ac61860a68c30c30c20d1861861861859a30c30c30c30c30c30c4ad1811bdf462b1861829a30c30c1ad1861861841a30c30c30c30b3461861861861861862268c30c30c30c30c30c30c30c5cd1861861861861861861861861861863d68c08c00405e3158c303b461860a68c30c306b461861861068c30c30c30c30cb461861861861861861862868c30c30c30c30c30c30c30c30c31bb461861861861861861861861861861861864661230230012bf8c5630c3053461861861068c30c30c30c2cd1861861861861871a30c30c30c30c30c3113461861861861861861861861863468c30c30c30c30c30c30c30c30c30c30c30c324b461861861861861861861861861861861861861861865861048c543b00188f8c3158c30c30c309b461861861861861c68c30c30c30c30c30fb461861861861861861862868c30c30c30c30c30c30c30c5cd18618618618618618618618618618e9a30c30c30c30c30c30c30c30c30c30c30c30c30c32930820820918a876002f8f18ac61861835a30c30c30c30c30e3461861861861861862268c30c30c30c30c30c30c50d1861861861861861861861863168c30c30c30c30c30c30c30c30c30c74d1861861861861861861861861861861861919841041041048c32302310e002f9f18ac61860a68c30c30c309b461861861861865a30c30c30c30c30c3113461861861861861861862868c30c30c30c30c30c30c30c30c30c30c321b46186186186186186186186186186186186186193d841041041041041041231530c30c3230231fe00311f08618ac61861835a30c30c30c30b3421861861861861c68c30c30c30c30c30fb4208218618618618618618ada10410430c30c30c30c30c30c30c6ed08208618618618618618618618618e9841041041041041041041041041048c30c30c30c30c32302328e00329f08ac2081da1041041ad0820820820859a10410410410410411134208208208208208208208ada10410410410410410410410c62d08208208208208208208208218618e9a10410410410410410410410410c30c30c86d0820820820820820820820820821861861861931841041041041041041041041041041041041041230c30c30c30c30c30c30c30c8c08ceb8011bfc208ac20820821068410410410410438d0820820820820821f684104104104104104112b42082082082082082082286841041041041041041041045cd08208208208208208208208208237684104104104104104104104104104104121b08208208208208208208208208208208208208208208208209186186186186186186186186186186190820829a7f0022e784561041053420820821068410410410410cb420820820820821c68410410410410410fb420820820820820820895a10410410410410410410456d08208208208208208208208208d1a1041041041041041041041041041047ad08208208208208208208208208208208243684104104104104104104104104104104104124b420820820820820820820820820820820820820825268410410410410410410410410410410410410410412ab082082082082082082082082082082082082082082082082082082462a618618618618618618618618618618618618618618618618618618619e5801cdb882082082082082462aac61861908207633d18a98618618242082083595f461861861820908208208208599a74618618618618208242082082082082087da374618618618618608208208ada30c30c30c30c30c3041041041046ed1861861861861861861820820820820820824968c30c30c30c30c30c30c30c30c30c304104104104104104104133b461861861861861861861861861861861861861861820820820820820820820820800215e31530c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304104104104104104104104104104001b2f186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186182082082082082082082082082082082000fd71041041041041041041041041048c8c08cac61861918118b7461861861918118e7462a6186186186191811947461861861861861864604657d186186186186186186460465dd1861861861861861861864604669d186186186186186186186186186191811a1f462a6186186186186186186186186186186186191811ac74618618618618618618618618618618618618618646046b7d18618618618618618618618618618618618618618618646046c9d18618618618618618618618618618618618618618618618646046d5d1861861861861861861861861861861861861861861861861861861861864604600105f186186186186186186186186186186186186186186186186186186186186186186460460011df186186186186186186186186186186186186186186186186186186186186186186186186186186460460014df186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186460460017df18618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618646046001adf186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186460460020df1861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861918118009ffc618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618646046002c7e2082082082082082082082082082082082082082082082082422b0820768410410420d082082082136841041041042cd0820820820820821f68410410410410410410450d08208208208208208208208b9a10410410410410410410410411a3420820820820820820820820820823a68410410410410410410410410410410c80d0820820820820820820820820820820821861931a10410410410410410410410410410410430c30c3293420820820820820820820820820820820821861861861865e68410410410410410410410410410410410430c30c30c30c330b420820820820820820820820820820820820820861861861861861867068410410410410410410410410410410410410410430c30c30c30c30c30cecd0820820820820820820820820820820820820820820861861861861861861861860008578410410410410410410410410410410410410410410410c30c30c30c30c30c30c30c30c300048bc2082082082082082082082082082082082082082082086186186186186186186186186186180025de10410410410410410410410410410410410410410410410410430c30c30c30c30c30c30c30c30c30c30c00152f082082082082082082082082082082082082082082082082082082186186186186186186186186186186186186000b571041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041048410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400248e0255dc0a0ab818dc7 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece35 : Works 26000000 52000000 2 1 2 3 8 86758607704 :=
  combine 39771555440 46987052264 (by decide) (by decide) piece33 piece34 (by decide)

private theorem piece36 : Works 26000000 52000000 2 1 2 2 4 156145098415 :=
  combine 69386490711 86758607704 (by decide) (by decide) piece32 piece35 (by decide)

private theorem piece37 : Works 26000000 52000000 2 1 2 1 2 246984146124 :=
  combine 90839047709 156145098415 (by decide) (by decide) piece31 piece36 (by decide)

private theorem piece38 : Works 26000000 52000000 2 1 2 0 1 249233838944 :=
  combine 2249692820 246984146124 (by decide) (by decide) piece30 piece37 (by decide)

private theorem block10 (k : ℕ) (hl : 26000000 ≤ k) (hu : 52000000 ≠ 0 → k ≤ 52000000) :
    rho k ≤ 24945/100000 :=
  from_tree 26000000 52000000 249233838944 k (by decide) hl hu piece38 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece39 : Works 52000000 130000000 3 1 2 0 1 2271309329 :=
  checked 102 0x118aaaaaaaab18aaaaaaac62aaaaac22aaaaa9064bcf9a3155555558c5555558c555546b22e8c5555558c55556315561150ec5b94b462aaab18aab08a8762dd18aaaac22aa8a639d2d80047bc62aaaaac22aaaa35a3155558c5630232b18ac62a1d89f2ce8c55556315563150ec5ba31556315545319e90c00233e315555563155558c5558c543b16e8c55584563150ec4f91b51e8c5555558c5555611556115545319e58d07800573801747004aaf18aaaaab18aaaac62aaaa358ff462aaaaac62aaab18aaa298e7462aaab08aaa298e75468c5555558c5555631554531ce8c555563158c08cac62a1d903462aac62a1d8b74ee8455556115563150ec5ba315563230230de8c543b29e845630232b08a986460462dd08a98618246181d8ff462b1860768c08c75bbb462aac62b1860768c303b2068c3158408c4fa4700122f8c55556315563158c08c43903462aac62b18118874618ac61860a68c30c14ca5a315563158c08c439037468c5558c563150ec4fa3158c303b462a1da3158c08c439b3462aac62b1811887462aa8a65fc0024fc00a5b8030af8c5555631556315545319e8455556115563150ec5ba315563150ec5ba2b462b08a876563158c8408c37a30c32302313e8c543b3fe8c563210230de8c30c32302316e8c30c30c3230c0ec7fa3158c303b460463adf7a315563158c303b460463ad18a87672c00475e315563158c303b462a1d903422aac6190811887461861918118b7462b18118875268c8408cac6190811887422a6186191860763fd08a9861861860871a30c5448c08c5b80044bc22aac22a61908118b7461861861068c30c30c3042cd18618618618618618618618208d1a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c104104f2d1862a20820918607645c004dde3155630c56302313e8c5630c305309181191b462a2082082461860a64bd1862b1861829a3230230de59c002a3c01893c62aac61862b1864204621c8da3158c303b461861835a30c30c30c30c32d1861861861861861862568454c30c3230231ce00122f18ac6181da30c30c3083461861861861668c30c30c30c30c30c312b46186186186186186186186186186186186186193da30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c33b30918618618608246181d92f0016d78c5630c0ed1861861861368c30c30c30c30c38d1861861861861861861862b68c30c30c30c30c30c30c30c30c31bb461861861861861861861861861861861861861861865861041048c30c30c30c1041048c30c30c20cdf800b0bc618ac6186186184da30c30c30c30c30e346186186186186187da30c30c30c30c30c30c3143461861861861861861861862e68c30c30c30c30c30c30c30c30c30c74c2082082082082082082082082091861861861861820820820820820823d600303f082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000d97845558c543b462a64604627d18ac61860a61048c08c99a1158410c14c2082091811963422a6082082082082461860a663d186186082082082082082082461861861861861c6a5d0822a61860820820820820820820820824361048c5630c30c1ad1861861861861871a30c30c30c30c30c30c30c30c62c20918ac61861835841041230c30430833b600170e008b7c042f7c62aaab18aab18a8762dd18aab18ac604621d18a87659d18aab18ac6181da30c30c30c26d18119af4618ac61860a61048c303b2c68c3158c30c14d1864604621cbf80055fc62aac62b1861829a30232068c5630c30c30830824604658d18ac6181da30c30c1ac2082091861829a0f462b1861860d61041041041041041230c30c30c30432d65a3158c303b461861835a30c30c30c30c10e3461824604627d83800b67c22aac208ac204627d08a986460462dd08ac2081d8c3048c08c99a11530c3041048c08c8ba11530c3041041041048c30c14cd3a10454c30c3041041041041230c30c308343e84561040ec618208208208208208208208246e8c54c30c30c30c30c30c30c30c104104104104104104104104104136b082091862b1861861841a30c30c30c30b3461861861861861862268c30c30c30c30c30c30c30c30c30c30c321b082082082422a618608208208208246186086084da07001037005d7f18aab18ac62a1d89f462b19181186f462a1d93746420465630c32302313e8454c30c3230c0ec7fa3158c303b460463adc5a3158c303b461864604627d1861861841a11530c30c30c30e3422a61861861820822268c5630c0ec2091820764cc002dbe30c5630c30c30c26d1861861861861871a30c30c30c30c30c30c30c30c30c30c30c3233082082422b0820761041041041041041048c30c30c10410cb566001eef18aab18ac6181da30231d68c3158c30c14d1861861861861871a3150ed1fa3158c30c14d1861861861361041041048c30c30c30430438d8ba3155631532302313e8c3048c08c4fa11530c30c3041041113462b1820768c30c10c20d18a991820762dd158005738019b700861e026f5c0b77bc62aaaaac62aaab18aab18a8762dca5a3155558c5558c56302310e8c55514cbfa315563158c303b462a1d903462aac62a1d8b74be00126f18aaaac62aac62b1811887462b18118873668c5558c5630c0ed1861861841a302332e8c5630c3053461861861861865848c30c14d1fa3158c303b461860a68c56302310e72c00337e315563158c303b460463ad18ac61861835a30c30c30c26c2460467dd18ac61861835a30c30c30c30c32c2082461860a6a1d1862b1861860d61041041041041048c30c30c3042cd59a3158c30c14d1861861841a30c30c30c30c10e3462a61918118b769e00322f18aab18ac22a1d89f462b1864604621d18a87653d186420465630c32302313e8c30c30c20d1862a6460462dd79a3158c32102310e8c30c30c20d1861861861368c30c30c30c30c30c30c304118b462a208246081d8e7000a3f8c5558c543b462b1861829a30232068c5630c3053461861861061230c10533ee8c5630c3053460468c5630c0ec4f9cb000bef0045de013e1e3155558c5558c56302310e8c543b2ce8c5558c3158c08c4fa3158c30c14c2091811933462b181188764e8c5630232b18a89181189f462b1860768c30c14c2082460466bd18618a882082082091861860d669d18ac61861835a30c3053296001a0f18aab18ac604621d18ac6181d848c08c81a3151041048c08c73a10431510410412302325e845610410530820820820820824618618610694d0822a618608208208208208208208208246186186186186186226d5d08ac2081da10410531820820820820820820820820820820989a3158c303b461861861861668c30c30c30c30c30c30c30c5cc2422a61861918118e700087f00499f08aab19181186f422b0820763048c08c8da11584103b182091811933422a6182082091811917422b08207630c3041041041048c30c306b4468456104105318618208208208208246186186184da9b420822a6186082082082082082082082090da30c30c30c30c30c30c30c30c30c10410410410410410410410410410413b3082462b1861829a30c30c30c30b346186186186186187d841041211530c30c1041230c30c1acbb8004b7802a778c3158c30c14d1861861861368c30c30c30c30cb461861861861861861895a30c30c30c30c30c30c3143461861861861861861861861863468c30c30c30c30c30c30c30c30c30c30c80d1861861861861861861861861861861861864968c30c30c30c30c30c30c30c30c30c30c30c30c30c32ab461861861861861861861861861861861861861861861861866468c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30cd4d1861861861861861861861861861861861861861861861861861861861861861861861800239e30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c0013af186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186000c7710410410410410410410410410410410410410410400a24f18ac61908118872b1862b1861829a30c30c30c30c30c3ed18619181189f5768c5630c30c308346186186184da30c30c30c30c30c30c30c30c62c2422a618618646181d91700096f8c5630c30c1ad1861861861861968c30c30c30c30c30c44d1861861861861861861861863161041041230c30c30c1041048c30c30c309b37e001c4f18ac61860a68c30c30c30c2cd1861861861861871a30c30c30c30c30c30c4ad18618618618618618618618618d1841041041041041041230c30c30c30410410410411730010f712315563158c303b460463ad18a8820918118cf462b1860761041041230c3053326845441041041041041041230c30c30c30432d27a10454c30c10410410410410410410410410492c246190811958c30c8c08c4fa30c30c3083461861861860865a30c30c30c30c30c30410456c2462b1860768c30c30c309b082462a6082091860860d64bd758007b780225f00ab5e0444be3155558c555546b462aaab18aab18a8762dd18aaa299c7462aaab18aab18a8762dd18aab18ac604621d18a99181189f462a1da2f462aac62b081188720600133f08aaaac62aac62a1d8b7422b1811958c30c8c08c4fa3158c08c43a17422aac6420461bd08a9861918118cf422a6186186091860764bd08a9861861860824618618610669d18ac6181da30c30c308346181d9af000dc7845558454c8408c4fa11530c32302319e8c30c30c3230231ce8c30c30c30410438d1861861861820820889a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c1041041041383461862a208246186083594700150f8c5558c3158c08c4fa30c3158c30c30c30c2cd1861861861861861f68c30c8c08c4fb33462b1860768c30c30c30c2cc2082461860861069bd18ac6191811887461864604627d1861861821859a3158c30c14d0811903776002bce01079e315563158c08c43a1155630c8408c43a3150ecb3a3158c8408c37a11530c308346186186184da3158c303b0918119036de8c5630c8408c43a11530c30c26d1861861861861968c30c30c30c30c30c30c30c30c30c10480d1862a20824604639c002efe30c5630c305346186186184da30c30c30c30c30c30c3143461861861861861861861861863461041211584303b0820820820824618618359f3000e5f8c3158c30c306b461861861861865a30c30c30c30c30c30c31434618618618618618618618618618dda30c30c30c30c30c30c30c30c30c30c30c32334618618618618618618618618618618618618618618618618618618618618619fd841041041210454c30c3041041041041041041048c30c30c30c30430fb61e003dce2462b1811958c31512302316e8c5630c0ed1861860d610412302338e8c5630c30c1ac2082082082461861835a0b422b0821829841041041041041048c30c30c30c2cd4da104115104104104104104104104104104104104104aac20918ac6420461bd1861860d68c30c30c30c2cd08a9861861860821f68c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10410400104e2091862b1861861841a30c30c30c30c30e3082091861860824618208610651de1800bef802f6700ef6f18aaaac62b1811958c55514c8da315563158c08c43a30c5630c3053462a1d933462b1811958c543b206e2d18aab18ac6181da1158c08c4394f462b1861829a30c30c30c26d18a986460462dd2da3158c30c14d1861861861861968c30c30c30c30c30c30c315b0908a9861860918607645c00243e3158c08cac62a64604627d18ac6181d8c1048c08c99a11530c1041048c30c106b2be8c3158c30c106b462a64604627cd7800623801f578c5630232b1862b1861860d68c30c30c30c30c30fb461908118875768c5630c30c3083461861861861668c30c30c30c30c30c30c30c30c31bb09186186184180046bc618ac61861861068c30c30c30c30c38d1861861861861861862561041041048454c30c30c30c10fb000a278c5630c0ed1861861841841041041041041041041041230c30c30c30c30c10410411730008cf121155611530c8408c5ba11530c30c8c08c73a30c30c30c10b3461861861820821c68454c30c30c30c10410450d1861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861860820820820800359c4123158c30c14d1861861861861871a30c30c30c30c30c30c30c31730820918a98208208246186086184d98f000abf004a2e012b7e3155558c5558c3158408c4f91b462aac62b1811887462b1861860d68c30c30c30c2cd1861829a27462b1861860d61041230c30430833868c3158c30c14d1861820d68c30c30c1042cd18ac61861835a1023236e0c00475e315563158c303b460463ad18ac61860a61048c08c99a3158c30c14c2082091860765ed08ac2081d841041041041041230c30c30c10b34d68454c30c1041041041041041041041048c30c30c30c30c30c30c30c30411bb7ce1230c3158c30c30c30c2cd1861861861861861889841048c5630c30c1ac20820824618618218246182183594756e0016ae00893e3155558c5558c543b16e8c5558c56302310e8c54c12302316e8c54c1041230c105322e8c5630c3041ad1824604621cbf8004cbc22aac22a64604627d08a9861918118cf422a618618646181d91746186186182082087da30c30c30c3041041044ac2461862b186186186185984104121041230410c1ac73ab70011878c5558c563150ec4fa3158c303b462a1da30c3043083462a64204627d3ba30c5630c305346186186084da30c30c30c30c30c1044ac2460820820918618218613657c00243e315563158c103b4609181188729e8c5630c0ed1861861861361048c30c10c1230c1041ac97aeb462aac62b1860768c103b2068c54c10c1230410c1ac97a3158c543b46081da3158c10414d0864604621cb3a93000b27002b2e009dfc023a38080df01efde070f3c19a3784df17 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece40 : Works 52000000 130000000 3 3 4 0 2 90893362419 :=
  checked 121 0x118aaaaab18aaaac62aac62aa8a633cb1a3155558c5558c561150ec4fa315563150ec5b9fb462aaab18aab18a8762dd18aaa299c70008ff8c5558455514cac62aac62b08ac604621c75a1158c08cac62a1d9035268c5558c30c563230230de40d18ac61861835a30c30c30c30c30e3422a61864604633d69a3155611532302313e8454c30c8c08c67a3158c08c43ac3000ecf8c55556315563158c08c43a3150ecb3a3155631532302313e8c5630c0ec609181191b462b181188761e8c5558c56302310e8c3158408c4f9cb000e4f004b8f18aaaac62aac62b1861829a30c0ec8da3158c32102310e8c543b29ec3d18aab18ac604621d18ac61861835a30c30c30c26d1864204621d21a3158c303b461861861068c30c30c30c30c30fb4618618618618618618618ad848c30c30c20c0025be3158c303b461864604627d1861861918607639d1862b181189f67e002f9f18aab18ac61860a68c08c81a3158c303b461861835a30c30c30c30c30e346046a2d18ac61861835a30c30c30c26d1861861861861871a30c30c30c30c30c30c3143082461918118870009d78c3158c30c30c20d1861861861859a30c30c30c30c30c3ed18618618618618618618618618d1841041041211530c30c30c32c00327e30c5630c30c1ad1861861861861968c30c30c30c30c30fb461861861861861861895841041041041041048c30c30c30c10438c00333e3158c32102310e8454c30c8408c67a11530c30c30c32d08a9861861860821f68c30c30c30c10410fb461862a2091860763fc00323c01d7fc62aac62b1860768c08c75a3158c30c14d1861861861368c08ce3a30c5630c30c3083461861861861861c68c30c30c30c30c30c312b091811bc3462b1860768c30c306b461861861861865a30c30c30c30c30c30c4ac208246181d800427c618ac61861835a30c30c3083461861861861865841041041041048c30c30c309b0008478c5630c30c3083461861861861668c30c30c30c30c38c20820820820820820820820820824618618618618618618608ad80061bc22b0820768410414d0820820d6841041041042cc20820820820820820820820820820820820820820820820820918618618618618618618618618618618618618608209618008a78908ac20465630c8408c43a11530c30c26d1861861861368c54c30c30c30410fb461861861861861861861861861860820824661048c3158c30c14c20820918618218419db00111700a2bf08aaaac22aa8a6845558456102310e8c543b2ce845610232b1864604621d08a9861861918118ff462b181188764e845558454c32302316e8454c30c8c08c67a11530c30c3048c303b25e8c30c30c30c1041230c30c308334e8c3158c30c30c20d181194b000d8f845610232b08a99081189f461864204627d1861861918118cf422a61861861821c68c30c30c30c10410fb461861861861861860820820823468c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304104104104139b4618ac61861861061041230c30c1aced800cebc22aac6420461bd08a986420462dd1861861841a11530c30c30c30e3461861861860821c68c30c30c30c30c30c30c30c30c30c30c304104127b0820918ac61860a68c30c306b082082082091861861820859acf0014e78c5558c56302310e8c3158c30c30c20d186182997b462b1861829a30c30c30c30c32c209186186182136a7d18ac6181da30c30c1ad1861861861861968c30c30c30c30c30c312b0820824618618618608658004cfc22aac62b181188746191811887422a6186091861829917422a61861860820918618608419a74618ac61860835a30c8c08c43997000d070045ce01b61c08ddfc62aaab18aab18ac6181da30231d68c543b3968c5558c56302310e8c5630c30534604640d1862b1861860d68c30c30c309b091811a0f462a1d8004cbc62aac618ac604627d1862b1861861841a30232968c5630c30c1ac209181194b4618ac61860a68c30c30c30c2cc2082091811a574618ac61861861061041041041230c0ed05a3158c30c14d1864204621cb3800a47c62aac62b1860768c30c306b460465fd1862b1861829841230232968c5630c30c1ad1861861841841048c08d07a3158c303b4618618358410410412302341e8c5630c305346186186184d841041041041041230c30c308362e843158410c30c309b082082082082082082091861861861859b2b4208ac20820821061041041041041041041041041041041041041041048c30c30c30c30c30c30c30c30c30c74c002cde3158c30c30c20d1861861861859a30c30c30c30c30c30c30c30c30c30c30c86d186186460462dc00273c019a7c62aac62b1811887462b1861860d61230232668c5630c0ed1861860d610412302338e8c5630c30534618618610610410412302344e8c5630c0ed1861860d61041041041230c0ed1fa10c5610430c3083082082082082082461861835a83420822b0820820841841041041041041041041041048c30c30c30c30cb74684561040ed0820820d61041041041041041041041041041041230c30c30c30c30c30c4ac0023fe11584103b08208208208208208208208208208208208208208208208273e123158c30c14d1861861841a30c30c30c30c30c3113461861861861861861861862e61048454c30c3041230c0ec978005c3803ca784555841158408c4fa11584103b1824204646d08ac20820a63041048408cb1a11584103b420820a61041041048c08cfba11584103b420820a610410410412302341e8410454410410410410412302334e845441041041041041041230c0ecdfa1045441041041041041041048c30c306b43e84561041053420820835841041041041041041041230c30c30c30b36ee84104561041041ac20820820820820820820820820957a11584103b082082082082082082082082082082094ba104561041041ac2082082082082082082082082082082097ba304104104104104104104104104104104104104104104104104104dac20820824618ac61861835a30c30c30c26d1861861861861861f68c30c30c30c30c30c30c50d18618618618618618618618618618e9a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c33230820820820824208a986186186082082082082461861861861669fc00675c02bebc62aac6460461bd1861908208298cf461861861068c30c30c309b462a61861861860820895a31530c30c30c30410410410462d18a9861861861861820820820820823d68c54c30c30c30c30c30c30c30c30410410410410412ab462a61861861861861861861861861820820820820820820985a31530c30c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041040010af1861861861861861861861861861861861861861861861861861861861861861861861861861861861861820820820820820820820820820800389e30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410410410410410410400266e2082082082082082462b1861829a30c30c30c26d1861861861861968c30c30c30c30c30fb461861861861861861895841041041041041041041041041041041041041041041048c30c30410410410410410410410410480c004fdc02fb78918aab18ac6420461bd08a99081189f3368c5630c8408c43a30c30c3083461861861861861c68c30c32302316ee0d1862b1861861841a30c30c30c30b3461861861861861861895a30c30c30c30c30c30c30c30c30c30c30c30c92d08a9861861918118ff000d978c5630c30c1ad1861861841a30c30c30c30c32d1861861861861861861864204669d1861861861861861861861861861861901a30c30c30c30c30c30c30c30c30c30c30c30c30c3293461861861861861861861861861861861861861861861861861861861861861861861861861860009a71048c30c30c30c1041230c30532ee00408f1862b1861861861368c30c30c30c30c38d1861861861861861889a30c30c30c30c30c30c30c56d1861861861861861861861861863768c30c30c30c30c30c30c30c30c30c30c30c30c30c30cb0d1861861861861861861861861861861861861861861861866161041041041048454c30c30c3041041041041230c30c30c30c30e352e00419f1862b1861861861859a30c30c30c30c30e3461861861861861862268c30c30c30c30c30c30c315b4618618618618618618618618c5a30c30c30c30c30c30c30c30c30c30c7ad1861861861861861861861861861861861861861865561041041041041041041041048c30c30c10410410410410410411bb001df7104123158c08cac62b1860768c08c75a30c5630c30c308346186186184da302341e8c5630c30534618618618616610412302344e8c5630c0ed1861861861361041041230c0ed1fa3158c30c14d1861861841841041041041041048c30c30c309b65e8411584104106b082082082082082082082082082082082461861861861861861861862e600124f08ac20820835a104104108308208208208208208208208208208208208208208208246186186186186186186186186186186186186186186186186199d8007af8820908aab08ac204621d08a99081189f422a61864204633d1861861918118cf422a6186186191860764bd08a9861861861820822568c30c30c30c304104104115b461861861861861861861861820820820820824c6104123158c303b46186186184da30c30c30c30c30c30c30c56c20820918ac6181d841041041230c3043048c304306b25ea1c002fbc0110f80553f01a2de08825c4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece41 : Works 52000000 130000000 3 7 8 0 4 69392936459 :=
  checked 87 0x462aaab18aab18ac22a1d89f236845555630c563210230de3ad08aab08a99181189f462a1d97f64e8c5558c3158454c8408c4f91b462b1861829a30c30c30c30b3422a61864204633d45a30c5630c30c1ad1861861861368c30c30c30c30c30fb4618618618618618618618618618618f5a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32f3422a618618619181191700127f845558454c8c08c4fa11530c32302319e8454c30c30c12302322e8c56302310e00100e0091fe3158c08cac62b1861829a30c30c3083422a61908118b74868c5630c0ed1861860d68c30c30c30c2cd1861861861861861861862b68454c30c3230231ce00128f18ac61860a68c30c30c30c2cd1861861861861864204651d18618618618618618618618b9a30c30c30c30c30c30c30c30c30c30c30c3233082461861861860918618299470011378c5630c3053461861861068c30c30c30c2cd18618618618618618618a1a30c30c30c30c30c30c30c56d1861861861861861861861861861861864368c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3230237ce1041041048411530c30c30c1041041230c30c30c30b346e0039cf08aab08a99081189f422a61864604633d0822a61861918118ff4208a986186182082461860a663d0822a61861861820820820918618618618619699d18618ac61861861861668c303b35600255e014bbe3158c08cac62b1861860d68c08c8da30c5630c30c3083461861861861861c68c08d2ba3158c303b461861861068c30c30c30c30c38d18618618618618618618a1a30c30c30c30c30c30c30c30c30c6ed19081186f000c7f8c5630c0ed1861829a30c30c30c26d1861861861861968c30c30c30c30c30c30c315b46186186186186186186186186186186190da30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3210236de1048c30c3210c0ec67800b5bc62b1861829a30c30c1ad1861861861368c30c30c30c30c30c44d1861861861861861861862b68c30c30c30c30c30c30c30c30c30c74d1861861861861861861861861861861861861861861861861866761041048454c30c30c30cb0017078c5630c3053461861861068c30c30c30c30cb461861861861861c68c30c30c30c30c30c312b461861861861861861861861863468c30c30c30c30c30c30c30c30c30c30c30c324b0820820820820820820908a986186186182082256002e0f0822b0820829a1041041083420820820861668410410410c30cb420820820821861862261041041041041041041041041041041041041041041041041041041041230c30c30c30c30c30c30c30c30c30c30c30c30c104104104104135300175784104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001dcf08aab08a986420462dd186186420462dd08a9861861918118ff46186186186191811917461861861820820822268411530c30c30c1041041045cd08a98618618208208208208208d1a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410006538918ac61861835a30c30c30c26c208246186186084da9f0025570154ef18ac6046563158c30c306b4604646d18ac61860a68c30c30c309b461861861861865a30235768c5630c3053461861835a30c30c30c26d1861861861861861862568c30c30c30c30c30c30c315b461861861861861861861861861863a68c08c00397e3158c30c14d1861861861368c30c30c30c30cb461861861861861861895a30c30c30c30c30c30c30c30c62d18618618618618618618618618618e984123023000fdf8c5630c0ed1861861841a30c30c30c30c30c3ed1861861861861861889a30c30c30c30c30c30c30c56d1861861861861861861861861861863d68c30c30c30c30c30c30c30c30c30c30c30c324b0820919081186f00152f8c5630c3053461861861861668c30c30c30c30c38d1861861861861861862568c30c30c30c30c30c30c30c30c68d1861861861861861861861861861863d61041041041230c30c1ac00487e30c3158c30c306b46186186186186187da30c30c30c30c30c30c4ad18618618618618618618618b9a30c30c30c30c30c30c30c30c30c6ec2082082082082082082082462a618618618618618958009b3c62b1861829a30c30c3083461861861861861c68c30c30c30c30c30fb461861861861861861861862e68c30c30c30c30c30c30c30c318b0820820820820820820820820820824618618618618618618608ad800a47c208ac20820835a1041041083420820820820865a1041041041041043ec2082082082082082082082082082082082082082082082082082082082082082082082082082082082082080048dc4104845558454c8408c4fa11530c32102319e8454c30c30c84303b22e8454c30c30c30410fb422a61861861820822268454c30c30c30410410450d1861861861861861861860820820820820919a31530c30c30c30c30c30c30c30c30c30c30c30c1041041041041041383082082462b1860768c30c30c20d1861861861859a30c30c30c30c30c30c4ac20820820908a9861861860820918618618419bf000be7004f4e02dc1c4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece42 : Works 52000000 130000000 2 1 2 3 8 86734052054 :=
  checked 155 0x108aaaac22aac22a1d8b7422b0811958454c8408c4fa1150ece5a1155611584103b190811903422a61864204633d08a9861861908118ff462a1d800403c22aac22b0820768408c75a30c32102313e8454c30c3210231ce8454c30c30c32302322e84561040ec61861820824604664d18ac604621c00375e115561158408c43a10454c8408c5ba11530c32102319e8411530c30c8408c7fa10454c30c30c32302325e8454c30c30c1041230c0ecafa30c30c1041041048c30c306b31e8c3158c30c306b460464cc004fbe115563210230de8454c32102316e8454c30c3210231ce8411530c30c32102322e8454c30c30c1048c08c97a30c30c1041041230c30c1acbba11530c30410410410410456d08ac2081d8c30410410410410410475d18ac618618358412302329600302f08aab08a99081189f422a61908118b74208a9861908118e7422a6186186420463fd0822a61861820908607651d0822a61860820820822568411530c3041041041041045cd08ac20820a630c30410410410410410481d1861861820820820820820820823768c54c30c30c30c30410410410410410410410410412ab462b1861829a30c30c30c26c2082091811a27002397845610232b0822a6420462dd0822a61908118cf422a61861908118e746186182090820829917422a6186082082087da10454c30c1041041041143422b08207630c30410410410410411d7462a618618608208208208208208208f5a30c30c30c30c30410410410410410410410492d1861861861861861861861861861861861860820820820820820820820820820800209c48c5630c30c1ad1861861861361041041048c303b50e00544f08aab1861829a30c30c30c26d1861861861861821f68c30c30c30c30c10444d1861861861861861860820823168c30c30c30c30c30c30c30c3041041041048cd18a9861861861861861861861861861820820820820961a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410004738820820824618ac6186186184d841041041041041041041230c30c30c30b3686004edf18ac6181da30c30c8c08c5ba30c30c30c8c08c73a30c30c30c30c8c08c8ba30c30c30c30c30c3230232be8c30c30c30c30c30c30c30c30c32302340e8c30c30c30c30c30c30c30c30c30c30c30c32302352e8c30c30c30c30c30c30c30c30c30c30c30c30c32302358e8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3230236ae8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32302376e8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32302300088f8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c001a0f1861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861860015d710410410410410410410484104561041041083420820820821661041041041041041041041041041041041041041041041230c30c30c30c30c30c30c30c11a3000d4f00ce9f18ac6181da30c30c1ad1861861861859a30c30c30c30c30e3461861861861861862268c30c30c30c30c30c30c50d1861861861861861861861863168c30c30c30c30c30c30c30c30c31bb461861861861861861861861861863a68c30c30c30c30c30c30c30c30c30c30c80d1861861861861861861861861861861861861861865568c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30ce0d18618618618618618618618618618618618618618618618618618618619d9a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c0010af1861861861861861861861861861861861861861861861861861861861861861861861860009178c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c300057bc6186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186000b878c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c001c4f1861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861800431e30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c300098388208208208208208208208208208208208208208208242082082082082082082082082082082082082082082082082082082082082082082091861861861861861861861861861861861861861861861861861861861861861860820820009170024fe029d1c41041048c5630232b18ac61860a68c30c30c30c2cd18119df462b1861829a30c30c3083461861861861668c30c30c30c30c30c312b46046f7d18ac61860a68c30c306b461861861068c30c30c30c2cd1861861861861861889a30c30c30c30c30c30c30c31734618618618618618618618618618618f5a30230010178c5630c0ed1861829a30c30c1ad1861861841a30c30c30c30c32d18618618618618618618a1a30c30c30c30c30c30c30c30c30c6ed1861861861861861861861861861861861919848c08c004afe3158c30c14d1861861841a30c30c30c30b3461861861861861c68c30c30c30c30c30c44d18618618618618618618618618d1a30c30c30c30c30c30c30c30c30c30c30c30c92d18618618618618618618618618618618618618618619618412302300185f8c3158c30c30c309b461861861861861c68c30c30c30c30c30fb461861861861861861862868c30c30c30c30c30c30c30c5cd18618618618618618618618618618e9a30c30c30c30c30c30c30c30c30c30c30c30c30c3293082082091811800bcbc62b1861860d68c30c30c30c30c38d1861861861861861889a30c30c30c30c30c30c31434618618618618618618618618c5a30c30c30c30c30c30c30c30c30c31d3461861861861861861861861861861861864661041041041230c30530017678c5630c305346186186184da30c30c30c30c32d1861861861861861889a30c30c30c30c30c30c314346186186186186186186186186186186190da30c30c30c30c30c30c30c30c30c30c30c30c30c9ed1861861861861861861861861861861861861861861961841041041041041048c30c30c3210231ce003c0f18618ac61861835a30c30c30c30b3461861861861861c68c30c30c30c30c30fb4618618618618618618618ada30c30c30c30c30c30c30c30c30c6ed18618618618618618618618618618e9841041041041041041041041041048c30c30c30c30c30c44c00639e3158c303b461861835a30c30c30c30b3461861861861861862268c30c30c30c30c30c30c315b4618618618618618618618618c5a30c30c30c30c30c30c30c30c30c31d3082082082082082082082082082082082082082082461861861861861861861861863460033af1862b1861861841a30c30c30c30c30e346186186186186187da30c30c30c30c30c30c4ad18618618618618618618a1a30c30c30c30c30c30c30c31734618618618618618618618618618dd841041041041041041041041041041041041041041041041041230c30c30c30c30c30c30c30c30c30c30c86c00771e104561041041ad082082082136841041041042cd0820820820820821f68410410410410410410450d0820820820820820820820823161041041041041041041041041041041041041041041041041041041041041041041041041041041041041048c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304104ecc0080bc410410410410412115561158410414d08119034208ac20820835848408ca5a104561041041ac2082420465ed0822b0820820841841041210233568411584104106b420820821061041041210234ae84104561041041083082082082090811a0b4208208a882082082082082090820861841a37422b0820768410410420d0820820821361041041041041041210410430c30c32c00205e1158410414d08208208418410410410410410410412b34208ac20820a684104106b42082082084d84104104104104104104104e3d08ac2081da1041053420820835a10410410426c208208208208208208208209f9a1158410414d0820820d68410410420c208208208208208208208208209d3a10410410410410410410410410410410410492d08208208208208208208208208208208208208208208208208267684104104104104104104104104104104104104104104104104104104104104104100042bc62a61861861860820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800365e30c30c30c30c30c30c30c30c304104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001fae2082082082082082082082082091862b1861861841a30c30c30c30b346186186186186187da30c30c30c30c30c30c4ad18618618618618618618a1a30c30c30c30c30c30c30c3173461861861861861861861861861864604687d186186186186186186186186186186186186191811aaf4618618618618618618618618618618618618618646046b7d18618618618618618618618618618618618618618618646046c9d18618618618618618618618618618618618618618618618646046d5d1861861861861861861861861861861861861861861861861861861861864604600105f186186186186186186186186186186186186186186186186186186186186186186460460011df186186186186186186186186186186186186186186186186186186186186186186186186186186460460014df186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186460460017df18618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618646046001adf186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186460460020df1861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861918118009ffc618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618646046002c7e2082082082082082082082082082082082082082082082082462b1860768c30c30c20d1861861861368c30c30c30c2cd1861861861861861f68c30c30c30c30c30c30c50d18618618618618618618618b9a30c30c30c30c30c30c30c30c31a3461861861861861861861861861863a68c30c30c30c30c30c30c30c30c30c30c80d1861861861861861861861861861861861861931a30c30c30c30c30c30c30c30c30c30c30c30c30c3293461861861861861861861861861861861861861861861865e68c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c330b461861861861861861861861861861861861861861861861861861867068c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30cecd1861861861861861861861861861861861861861861861861861861861861861860008578c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c300048bc6186186186186186186186186186186186186186186186186186186186186186186186186180025dc4104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104121158410414d0820820821368410410410410438d0820820820820821f684104104104104104112b420820820820820820820822e68410410410410410410410410468d08208208208208208208208208208e9a1041041041041041041041041041047ad082082082082082082082082082082082436841041041041041041041041041041041048cc20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820037bf0147fe05329c0e28382d4cf (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece43 : Works 52000000 130000000 2 1 2 2 4 156126988513 :=
  combine 69392936459 86734052054 (by decide) (by decide) piece41 piece42 (by decide)

private theorem piece44 : Works 52000000 130000000 2 1 2 1 2 247020350932 :=
  combine 90893362419 156126988513 (by decide) (by decide) piece40 piece43 (by decide)

private theorem piece45 : Works 52000000 130000000 2 1 2 0 1 249291660261 :=
  combine 2271309329 247020350932 (by decide) (by decide) piece39 piece44 (by decide)

private theorem block11 (k : ℕ) (hl : 52000000 ≤ k) (hu : 130000000 ≠ 0 → k ≤ 130000000) :
    rho k ≤ 24945/100000 :=
  from_tree 52000000 130000000 249291660261 k (by decide) hl hu piece45 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece46 : Works 130000000 400000000 3 1 2 0 1 2303086191 :=
  checked 115 0x422aaaaaaaac22aaaaaab08aaaaab18aaaaaa4192f3e68c55555556315555561155551ac8ba315555563155558c5558c543b16e52d08aaaac22aac22a1d8b7462aaab18aaa298e74b60011ef18aaaaab08aaaa8d684555563158408cac22b18a87627cb3a3155558c55584543b16e84555546b3be00100f08aaaaab18aaaac62aac22a1d8b7462b08a87654b745684555555845555631556315545319e58d0780050f8015b700478f18aaaaab08aaaac62aaaa358ff462aaaaac62aaab18aaa298e7462aaab18aaa298e75468c5555558c5555631554531ce8c555563158c08cac62a1d903462aac22a1d8b74ee8c55556315563150ec5ba3155630c56302313e8c543b2fe8c5630232b18a882460462dd18a88208246181d8ff4618ac61860a68408c8dbeb462aac62b18118874618ac61860a68408c8da1150ed558009dbc62aaab18aab18a8768c56102310e59d18ac6046563158c303b46181d903462b1861860d68c30c30c20d08119c7462aac62b181188720600139f18aab18ac62a1d89f462b1820768c543b462b08118873668c5558c563040ec4fa115545332e0012de00625c01b0bc62aaab08aab18aaa298cf422aac62aac62a1d8b7462aac62a1d8b74268c563150ecac62b1820768c1048c08c4fa3150ece5a315848c08c37a3041048c08c5ba1151041041048c303b25e8c5630c0ed18607640c0021be315563158c303b460463ad08a87672c00497e315563150ed18ac6081da3150ec81a3230232b1824604621d18a8768c56302310e92d18ac61864604627d186082460462dd1862a29a1041041ad1862a246181d8cf7d68c5630c0ed1861860d68c30c32302316e8c543b42081da10410410410b34618618208208208208208208208dda30c30c30c30c30c30c30c30c30c30c30c304104104104104104104104104f2d1862a20820918207645c00567e3155630c5630c0ec5ba3158c30c14c24604646d18ac61861835a30c30c30c26c2082461820a695d18608ac2460461bc8180062380341f8c5558c56302310e8c3158c30c14d181191b462b1861829a30c30c1ad1861861841a30234868c5630c3053461861835a3023461861861860865a3048c08c43b3b462b1861829a30c30c308346186186184da30c30c30c30b3461861861861820822268c30c30c30c104104112b462a20820918118e7000d478c30c5630c30c1ad1861861861368c30c30c30c2cd1861861861861860822568c30c30c30c30c30c30c30c30c30c30c104104127b46186186186186186186186186186186186186186186186182082082082766121041041041048c303b25e002f8f18ac6181da30c30c30c26d1861861861861871a30c30c30c30c30c30c30c56d1861861861861861861861861823768c30c30c30c30c30c30c30c30c30c30c30c30c304104b0c20820908a8820820820820820918618618419ef0016778c3158c30c30c309b461861861861861c68c30c30c30c30c30fb461861861861861861862868c30c30c30c30c30c30c30c5cd18618618618618618618618618618e9a30c30c30c30c30c30c30c30c30c30c30c30c30c3293082082082082082082082082090820820820820820820820820820820820820820820825b6003e8f08ac20820835a10410410426c20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800579e315563150ed18ac61860a68c08c81a3158c30c14c2091811933462b1861829841041230232c68c5441041041041048c30c14cc7a1151041041041041041041041048c30c30c30c30c38d63a1041041041041041041041041041041041041049ec2091862b1861829a3023460468c30c30c30410cb461861861860820822268c30c30c30c30c30c104104118b082462b1861860d61041048410414cd580074f8027df0159cf18aaaac62aac62a1d8b7462aac62b18607627d18a8765fd18aab18ac6181da30c30c30c26d18119af4618ac61860a68c30c30c30c30c30fb091811a574618ac60468c303b42091811887366001a1f18aab18ac61860a68c303b2368c5630c30c30834618618618616612302344e8c5630c0ed1861860d68c30c30c30c30c38c208246186186184db4b462b1861860d61041041041041041230c30c30c30410411136268c5630c0ed1811a1023460820a68c30c30c30410410444d1862a20908118cf7ce003a9f18aab1862b181189f462a20918118b7462b1860761041230232668c54410410412302322e8c5441041041041041230c305334e8c3151041041041041041048c30c30c20d0fa11584103b0820820820820820820820820820820820825be8454410410410410410410410410410410410410410410410410410410413cb082091862b1861861841a30c30c30c30b3461861861861861862268c30c30c30c30c30c30c30c30c30c30c321b082082082462a208208208208208246082082084da0700103700619f18aab18ac62a1d89f422b09181186f462a1d93742460465610412302313e841041048c303b1ce8c5630c0ed18118eb6e68c563040ed18209181189f4618a8a6841230c305316e8410410410410438d18ac6181da30c30c30830918119af000b4f8c5630c0ed1861860d68c30c30c20d1861861861859a30c30c30c30410e3461861861861820822268c30c30c30c30c30c30c30c3041041041048cc20820918ac6181d841041041041041041230c10410410432d59800a9bc62aac62a1da3158c08d1860768408c9ba30c5630c30c1ad1861861841a30c30c30c30c10e3462a1db03462b1861829a30c30c30c26d1861861861861871841041048410410410410cb7e68c5558c5448c08c4fa30c54412102319e8c5441041041041230c30c30430432cf7a3158c30410420d18a89181189f35e00180e007ddc0271f80b217035eff18aaaaab18aaaac62aac62a1d8b7462aac22a1d8b74568c55556315563150ec5ba315563158c08c43a3158c08d1860763ad18aaa29a93462aac62b1860768c543b2068c55584543b16e97c00347e315563158c08c43958c5558c3158c303b16e8c543b32e8c5558c5630c0ed1861861841a302332e8c5630c3053461861861861865848c08d07a30c563023420468c56302310e66c00307e315563158c303b460463ad18ac61861835a30c30c30c26c2460467dd18ac61861835a30c30c30c30c32d186186186186186188984123040edc9a30c5630c30c1ac2082082082082091861861860820820889b13462b1860768c08d0811a1041053461861861860820820822868c5630c305309081191b0008c7003cef18aab18ac62a1d89f462b18a8768c543b2068c5630c0ed1860829a3150ed0820829a30c5630c30534604646d9fa30c5630c3053462a1da1040ed0820820841a30c30c30c30410410410410411a3462b1861860d610484303b2c600166f18aab18ac604621d18ac61860a68408c81a3158c30c14d18618618418484303b3be8456304561040ec5b91b000af70045de01553e3155558c5558c56302310e8c543b2ce8c5558c3158c08c4fa3158c30c14d1861861861361230c0ecfba3158c30c14d18607646c0023fe3158c08cac62b1861861841a30232668c5630c0ed1861829841048c30c14cefa30c3151041041041230c30c308337e8c5630c0ed1861829a30c30c3083461860a690c0042be315563158c08c43a3158c303b461861835a30232fe8c5630c30c1ac20824604658d18618a88208209181192f462b1861829841041041041041230c30c30834a684561040ed0861829841041041041041041041041041048c30c30c30c30c30c44c0020fe115104104104104104104104104104104104104104104104104ced18ac61860a68c30c306b461861861861668c30c30c30c30c30c30c1045cc24618a8a600115e00a4be315561230230de8c5630c0ec209181191b462b1860761041230232668c54410410412302322e8c5630c0ec2082082082082091861860d688d18a882082082082082082091861861861368dd0820820820820820820820820820820820820824f684104104104104104104104104104104104104104104104104104104104ecc20918ac61860a68c30c30c30c2cd1861861861861861f61041048c5441041041048c30c30420cc78004cf802a9f8c3158c30c14d1861861861368c30c30c30c30cb461861861861861861895a30c30c30c30c30c30c3143461861861861861861861861863468c30c30c30c30c30c30c30c30c30c30c80d1861861861861861861861861861861861864968c30c30c30c30c30c30c30c30c30c30c30c30c30c32ab461861861861861861861861861861861861861861861861866468c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30cd4d1861861861861861861861861861861861861861861861861861861861861861861861800239e30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c0013af186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186000c778c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c300072b88208208208208208208208208208208208208208017ffe3158c08cac62b1811a30231a68c3158c30c14d1811a30234609181188742e8c5630c3053461861835a30c30c30c26d1861861861859a30c30c30c3041043ed08209181189f0009af8c5630c0ed1861829a30c30c308346186186184da30c30c30c30432d186186186186186186182082316123151041041230c0ec8b80068bc62b1861860d68c30c30c30c30cb461861861861861862268c30c30c30c30c30c30c30c318b0820820908208208208208208246186186084d9ef000e878c5630c3053461861861861668c30c30c30c30c38d1861861861861861862568c30c30c30c30c30c30c30c30c68d1861861861861861861861861861863d61041041041041041210410410410410410410456c0052fc48c5558c5630c0ed18118eb462b1861861841841230232c68c5630c0ed1861860d61041048c30c30c20d1fa3151041041041041041048c30c30c30c10438d33a11510410410410410410410410410410410410412930918ac6191811887461820918118b742081da10410410426d186186186182082082082082082376123158c303b461860a68c30c30c109b082462a2082091820763fd9b80084f8026cf00d86e05073e1155558c555546b462aaab18aab18a8762dd18aaa299c7462aaab18aab18a8762dd18aab18ac604621d18a89181189f422a1da2f422aac22b181188720600133f18aaaac62aac62a1d8b7462b181195841048c08c4fa3158c08c43a17462aac2460461bd18a8820918118cf462a2082082091860764bd08208208208209186186184198f462b1860768c30c30c20d0811997000d678c5558c5448c08c4fa31510412302319e8454410410412302322e841048c30c30c20c7fa10410410410432d18618618618618618608208208208208208208208208208208208209c1a30c3158c30c30c30c30cb08242081d9f300166f8c5558c56302310e8c5630c30534604640d18618ac61861861861668c30c30c30c30c30fb462a1dacf462b1860768c30c30c30c2cc2082420820a68fd08ac6091811887420824604627d18208208246186083592f462b1860829a10232060010de0060fc0229fc62aac62b1860768408c75a3158c303b462a1da3150ed18a87672d18ac61860a68c30c306b461861824604633d0820768410410420d18ac6181d848c08c8180047fc62b1861829a30c30c1ad1811a3150ed0820829a30c30c30c3041041041041173461861861861820820820820820820824068c3151041230231ce001d3f18ac6181da30c3053461861861068c30c30c30c2cd1861861861820871a30c30c30c1041043ed18618618618208208208a1a30c30c30c30c30410410410411a30820918ac6181d841041041041230c30c30426d11800a9fc618ac61861835a30c30c30c30c32d18618618618618618618a1a30c30c30c30c30c30c30c30c1046ed1861861861861861861861861861860820919a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304104104fec2082082091862a208208208208208208208208246186186186082082226c9c007c5c48c5630232b1862b1861861841a30232968c5630c0ed1861860d61041230c30533ee8c5630c30c1ac20820820824618618610688d18ac61860a61041041041041041230c30c30c30432d59a11584103b08208208208208208208208208208208208208208208208208209f384123158c30c306b461860918118b74618a8a68410410420d0820820820820871a30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041000413882461862b1861861841a30c30c30c30c30e3082091862a208208242182083595f7e600326e00d47c045b7c62aac62b1811887462aa8a656315563158c08c43a3158c303b461820a68c543b2fe8c5630232b08a87640deba315563158c30c14d1811903462b1811a30c305342046848c08c379e7462b1860768c30c14d1811a304105346186186186082087da3151048c303b19effd1862b1811a3023461861861821668c30c30c30410438d1861861861861860820822b612315104104123040ec8b8005afc62b1811958c5448c08c4fa3158c303b082091811933462a2082082091861821841977422b1860820d68c5448408c4f997000c470050ef18aab18ac604621d1862b1861829a30c30532968c5630c0ed1861860d68c30c30c30c30c30fb462a1dabb462b1861861841a30c30c30c30b34618618618618618618618618618dd84848c303b10e0011bf1862b1861861841a30c30c30c30c30e3461861861861861861895841041041210410410426c00259e3158c303b461861861068c30c30c30c30c30fb461861861861861862261041041041041041041048c30c30c30410410410410410410411eb000e1f12315563151048c08c5ba3151041048c08c73a1151041041041230c30532be8410410420d0820820820820871a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410410410410410410410410410006b3882462b1860768c30c30c20d1861861861861871a30c30c30c30c30c30c30411730820918a88208208242082083595f000b87004b6e014f1e1155558c1155630456102313e4cd18ac6046563158c303b46181d903462b1861860d68c30c30c30c2cd08119f7462b1861860d68c30c30c30c30c38c2090820769bd1862aac61860820820865a3158c30c106b4604646d5180094fc62aac62b1860768c08c75a3158c30c14d1861861841848c30c14cfba3158c30c14d1861861861361041230c0ed13a3158c303b082082082082082461861861860821c6a6d08a8820820820820820820820820820824618618618618618618608208208ddbff091862b1811a3023461820a68c30c30c30410438d186186186186082082256104123158c30c306b082082090820820d676c00309c01347c62aaab18aab08a8762dd18aab18ac604621d18a882460462dd18a882082460860a645d08ac61821835a1048408c4397f000997845631512302313e8c5441048c08c67a3151041041230c0ec8ba11510410410410410410456d1861860820820820820820820820820901848c30c5630c30c30c30b3082082420824218208358e756e00278f08aab08ac62a1d89f462b1860768c543b42081da3158c30c106b4604646d55a3158c30c14d1811a1040ed1860820821368c30c30c304104104112b0918618a882082090820820d65dc0029be3158408cac22b0860768412102310e53d18ac6181da30c305346186186084d841230410410410b35d68c5558c563040ed18118eb462b1860761041210c1041acbda1158408d082076845630c0ed0824604621ca7a63000b2f002c6e00a79c025f7808abf02287e07dcbc1d1ef859477 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece47 : Works 130000000 400000000 3 3 4 0 2 90932716609 :=
  checked 121 0x2315555563155558c5558c543b16e8c5558c55514c67a43462aaab18aab08a8762dd18aab18ac61860a68408c81a315563150ec5ba5f462aaab18aab18a8762dd18aab18a8762dd15800627c62aaab18ac60465631554532368c5558c5630234604634d18ac6181da302342460461bcc1a3158c08cac62a1d90300084f8c5558c56302310e8c5630c0ed1861829a10232ce8c5630c0ed1811a3023461820a6848c08c37a4b462b1860768c08d1811a3023461861861860821c68c30c30c30c10410444d18a8820918118cf0009878c5558c5448c08c4fa3158c303b08246181d933462b1860768c103b206e8c006f7e3155558c5558c56302310e8c543b2ce8c5558c5448c08c4fa3158c303b08246181d933462b1811a3040ec75b8b462b1811958c3158c08d18207640d08a8768bc00403c01cd7c62aac62a1d958c5558c3158c08c4fa3150ecbfa315563158c303b460463ad1862b1861860d68c30c30c309b461820a689d18ac6181da3048c08c43a3150ecd9800593c62b1811958c5630c30c1ad1860764cd18ac61860a68c30c30c20d1861861861368c30c8c08c4faef462b1860768c30c30c20d1861861861861861f68c30c30c30c30c30c30c315b090918607621c0025de3158c103b460824604627d0918607621d1862b181189f5be0034bf18aab18ac61860a68c08c81a3158c303b461861835a30c30c30c30c30e346046a2d18ac61861835a30c30c30c26d1861861861861871a30c30c30c30c30c30c3143082462a1d80049fc618ac61861861068c30c30c30c2cd1861861861861861f68c30c30c30c30c30c30c30c30c68c2082082090820820841800607c618ac61861835a30c30c30c30c32d1861861861861861f68c30c30c30c30c30c312b461861861861861861861861861863a61041041041041048c30c30c30c10410410410410468c00485e3158c303b461820918118b7460820824604633d082461860a62dd0820820820859a30c30c10410410410410410410411d3461862b1861861861859848408cd58008038042978c5558c5630c0ed18118eb462b1861829a30c30c30c26d18618299f74618ac61861861068c30c30c30c30c38d1861861861861861862568c30c30c30c30c30c30c30c30c30c74d18118005a7c62b1860768c30c306b461861861861865a30c30c30c30c30c30c4ad18618618618618618618618618d1841230c0ec002ede30c5630c30c1ad1861861841a30c30c30c30c32d18618618618618618618a1a30c30c30c30c30c30c30c3173082082082091861861861820820889800773c62b1861861841a30c30c30c30b3461861861861861c68c30c30c30c30c30c44c208208208208208208208208209186186186182082082082082316001dbf18ac6181da30c3053461861835a30c30c30c30b30820820820820820820820820820820820820820820820820824618618618618618618618618208208208208208208258600229e2462b1861829a30c12302313e8c543b4618a8a68410414d1861860820820820820820820823768c30c30c3041041041041041041041041048cc2091862b18618298410412104105335600247e018efe3155558c55514d18aab18ac604621d18a87659d18ac6046561048c08c43a3151041041230231fe8c5630c0ec4fb3f462aac62a20918118b7462a20824604633d18a88208208246181d92f422a2082082082082082461861861067bd1862b1861861841a3023296001c3f08aab09181186f422a20918118b7420820918118b742082082082460463fd09186182989f4208208208216684104104104104104104104104104104104124b4618618618618618208208208208208208208208208208208208208209cda30c5630c30c3083082091820766ac006c1e3158c303b461820a68c3041048c08c67a3150ed18a8768410414d0820820821368410410410410438d1861860820820820820820820820820820820824f6104123158c30c14d1861860d68c30c30c30c2cc2082082090820820841b6300173f8c5630232b18ac6181da30c305346181d97f462b1860768c30c306b46186186184da30c10534e68c3158c30c14d186186186186196104848c30c14c4fabb462b1860768c30c306b461861861861865a30c30c30c30c30c30c4ac2082090820820841800487c62aac62b18118874618a8918118b7462a2082091861829917462a20820820820918618218419a74608ac61821835a1048408c43997000d67004ece01d93c0a547c62aaab18aab18ac6181da30231d68c543b3968c5558c56302310e8c5630c30534604640d1862b1861860d68c30c30c309b46186186186186187da30c0ed99a30c56302313e00194f18aab1862b181189f4618ac61861861068c08ca5a3158c30c306b461861861861865a30c30c30c30c30c311346046d2d1862b1861829a30c30c30c30b3461861861861861862261041230c30537568c3158c30c30c20d1861861861859a30c30c30c30c30c3ec20820824618618610600108f18ac61860a68c30c30c20d1861861861368c12302310eb5c008a9e315563158c303b461861835a30232fe8c3158c30c14d1861861861859848c08d07a3158c30c306b4618618610610412302341e8c5630c0ed1861860d68c30c30c30c2cd1861861861861961041048c08dd7a3158c30c14d1861861861361041041041041048c30c30c20d8ba30c5630c30c30c26c208208208208208208246186186186166cad08ac20861835a30c30c3083082082082082082082082082082082082082082082461861861861861861861861860823a600185f18ac6181da30c3053461861861068c30c30c30c2cd1861861861860871a30c30c30c30c30c30c30c30c30c10410486d082082460462dc00369c01e73c62aac62b1811887462b1861860d68c30c30c309b4604677d18ac6181da30c30c1ad1861861861859841230235168c5630c3053461861861068c30c30c309b08208246046b4d18ac6181da30c30c1ad1861861861361041041048c303b5d68c3158c30c30c20c2082082082082091861860d6a0d18618ac61861861061041041041041041041041041230c30c30c30c32dd1a3158c303b461861835841041041041041041041041041041048c30c30c30c30c30c312b0008ff84561040ed08208298410410410410410410410410410410410410410410410410410410410410410410410410410410410400190e24618ac61860a68c30c306b461861861861668c30c30c30c30c30444d18618618618618618618208b984123151041041048c303b25e001a7e01265e3155630c56302313e8c5630c0ec209181191b462b1861829841041230232c68c5630c0ed1861829841041041230233ee8c5630c0ed1861829841041041048c08d07a30c3151041041041041048c08cd3a1151041041041041041041230c0eceba11584103b420820a61041041041041041041048c30c306b5fe845441041041041041041041041041041230c30c30c30b35ee8456104105308208208208208208208208208208208208208208209b7a11584103b08208208208208208208208208208208208208208208208208208208200085f845441041041041041041041041041041041041041041041041041041041041041041040011cf0822a20820820820820820820820820820820820820820820820820820820820820820820820820009d71041041230c5630c30c1ad1861861861368c30c30c30c30c30fb461861861861861861862868c30c30c30c30c30c30c30c30c30c74d186186186186186186186186186186186186186186186186199184104104104121151041041041041041041041230c30c30c10b34fe0033ae01923e115561210230de841048408c4fa1041048408c5ba1041041048408c73a11510410410412102325e845441041041041041210232ee8454410410410410410412102334e8454410410410410410410484103b3ae84104104104104104104104118b420820820820820820820820823468454410410410410410410410410410480d08a88208208208208208208208208208208249684115104104104104104104104104104104104127b422a208208208208208208208208208208208208252684544104104104104104104104104104104104104104b0d18a8820820820820820820820820820820820820820820826168c544104104104104104104104104104104104104104104104104104104104104100042bc6186082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000e278c30c30c30c30c30c30c30c30c30c30c30c30c30c104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104100099b8820820820820820918ac61860a68c30c30c309b461861861861865a30c30c30c30c30c3ed1861861861861861862568c30c30c30c30c30c30c30c318b461861861861861861861861861863a6104104104104104104104104104104104104104104121151041041041041041041041041041041041041041041041041048c30c30c30c30c30c30c30c30410410480c002cbc0113f808d1f12315563158c08c43a30c5630c30c1ad18119334618ac61861835a30c30c30c26d18119f7462b1861829a30c30c308346186186184da30c30c30c30c32d18a89181189f7c68c5630c0ed1861860d68c30c30c30c2cd1861861861821968c30c30c30c10410fb461861861860820820895a1041048c08c5b80065bc618ac61860a68c30c30c20d1861861861859a30c30c30c30410e346186186186082087da30c30c30c3041041044ad1861861861861861861861820820820820824968c5441041048c08c7f800977c618ac61861835a30c30c3083461861861861865a30c30c30c30c30c30c3041173461861861861861861861861820820824068c30c30c30c30c30c30c30c30c30c30c104104104a4d1861861861861861861861861861861861861861861861861861861861861860820820820820800269c4121151041041041041048c30c14cd3801037c618ac6186186184da30c30c30c30c30e3461861861861861862268c30c30c30c30c30c30c315b4618618618618618618618618618dda30c30c30c30c30c30c30c30c30c30c30c30c30c30c32c346186186186186186186186186186186186186186186186198584104104104121151041041041041041041041041041230c30c30c30c30e361e00437f1862b1861861861859a30c30c30c30c30e3461861861861861862268c30c30c30c30c30c30c315b4618618618618618618618618c5a30c30c30c30c30c30c30c30c30c30c7ad1861861861861861861861861861861861861861865568c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30cecd18618618618618618618618618618618618618618618618618618618618618618618618618600097710410410410410410410484544104104104104104104104104104104104104104104104c8c00c91c41048c5630232b18ac6181da30231d68c3158c30c30c20d1861861861368c08d07a3158c30c14d1861861861859a30c30c30c30c30c3ec209186076d2d18ac6181da30c30c30c26d1861861861861861f61041048c30c30c20dc9a3158c30c14d1861861841a30c30c30c30c32c2082082082082091861861861821960010ef1862b1861860d61041041041041041041041041041041048c30c30c30c30c30c1041045cc00249e1151041041041041041041041041041041041041041041041041041041041048c30c30c30c30c30c30c30c30c30c30c30c30c30c104104104133b000ebf10412315563158c08c43a31512302313e8c5441048c08c67a1151041041048c08c8ba1041041041048c303b25e84104104109b420820820820820820820820820820820820925a115104104104104104104104104104104104104104aac20824618ac61861835a30c30c3083461861861821668c30c30c30c30c30c104115b46186186186186186186186186186186182082093d841048c5630c0ec2082082090820820d670c00465c014d380638f021aee0afadc4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece48 : Works 130000000 400000000 3 7 8 0 4 69406333080 :=
  checked 128 0x8c55556315563158c08c43a3150ecb3a315563158c08c43a3158c303b461861835a30232fe8c563150ec4fb73462aac62b1811887462b1860768c30c14d18119674618ac61860a68c30c306b460468c543b4268c5630c0ed1861860d68c08d1811a1040ed09181186f58e8c5558c5448c08c4fa3150ecbf800967c62aac62b1811887462b1861829a30232068c3158c30c14d1861860d68c08cd7a3158c30c14d1861861841a30c30c30c26d1861861861861968c5448c08c4fbe3462b1861860d68c30c30c20d1861861861368c30c30c30c10cb461861861860820822268c5441048c08c67800567c62b1860768c30c14d1861861841a30c30c30c30b3461861861860821c68c30c30c30410410fb4618618618618618618618208208208f5a30c30c30c30c30c30c30c30c30c30c30c10410410410412f3462a20820820918119170016878c5558c5448c08c4fa31510412302319e8c54410410412302322e8c5630c0ec4f80041b803bc78c5558c3158c08c4fa30c5630c30534604646d18ac6181da30c30c1ad1861861861368c303b4b68c3158c30c306b461861861068c30c30c30c2cd1861861861860871a10412302313e00110f18618ac61861835a30c30c30c26d1861861861859a30c30c30c30c1043ed1861861861861820820822b68c5441041230231ce00195f18ac6181da30c30c1ad1861861861859a30c30c30c30c30c1113461861861861861861820822e68c30c30c30c30c30c30c30c30c3041041048cc20908a882082082082461860a65dc00489e3158c30c14d1861861841a30c30c30c30b3461861861861861861862868c30c30c30c30c30c30c315b46186186186186186186186186186186190da30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c13b3082082082422a2082082082082082082082461861861861669fc00743e3155631512302313e8c5441048c08c67a10410412302319e8c3151041041041048c30c14cc7a1151041041041041041041041230c30c30c30c32d4ba30c3158c30c30c30c2cd18618299c30012df00c90f18ac6181d958c5630c30c1ad186182994b4618ac61861861068c30c30c30c30c38d1861860d6a7d18ac6181da30c30c3083461861861861861c68c30c30c30c30c30c30c50d1861861861861861861861861863768c543b000c178c5630c0ed1861829a30c30c30c26d1861861861861968c30c30c30c30c30c30c315b46186186186186186186186186186186190da30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304cec2090918607621c0056fe3158c30c14d1861860d68c30c30c309b461861861861861862268c30c30c30c30c30c30c315b461861861861861861861861861863a68c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c333b082082420820835800b23c62b1861829a30c30c3083461861861861865a30c30c30c30c30e3461861861861861861895a30c30c30c30c30c30c30c30c31a3461861861861861861861861861861861861925a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30cb6c208208208208208209182082082082082082082082082082082436003d7f1862b1861829a30c30c3083461861861861668c30c30c30c30cb461861861861861862268c30c30c30c30c30c30c30c318b082082082082082082082082082082082082082082082082082082082461861820820820820820820820820820820820820820820820826a600351f0820822b0820820841a10410410410b30820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820019178c5558c54412302316e8410412302316e8c5441041048c08c7fa1151041041041048c08ca3a1151041041041041041048c30c30c20d03a1041041041041041041041230c30c30c30b349e84104104104104104104104104104104104104104104b0d1861861861861861861861861861861820820820820820820820820820820820820820820820820820820820820820820820800329c48c5630c30c1ad1861861861368c30c30c30c30c30c30c30c318b0824618208209186182991700096f00604e03259e3158c08cac62b1861860d68c08c8da3158c30c14d1861861861368c30c30c30c30cb46046aed18ac61860a68c30c306b46186186184da30c30c30c30c30c30c4ad1861861861861861861862b68c30c30c30c30c30c30c30c30c30c74d1861860d6001ddf18ac61860a68c30c30c309b461861861861865a30c30c30c30c30c30c4ad1861861861861861861861863168c30c30c30c30c30c30c30c30c30c74d1861861861861861861861861861861861861861861861979848c30c30c309b0016d78c5630c0ed1861861841a30c30c30c30c30c3ed1861861861861861889a30c30c30c30c30c30c30c56d1861861861861861861861861861863d68c30c30c30c30c30c30c30c30c30c30c30c324b0820918207600298f18ac61860a68c30c30c30c2cd1861861861861871a30c30c30c30c30c30c4ad18618618618618618618618618d1a30c30c30c30c30c30c30c30c30c30c7ad1861861861861861861861861861861861861861865561041041048c30c30c30c10410444c00639e30c3158c30c306b46186186186186187da30c30c30c30c30c30c4ad18618618618618618618618b9a30c30c30c30c30c30c30c30c30c6ed1861861861861861861861861861861901a30c30c30c30c30c30c30c30c30c30c30c32330820820820820820820918618608208208208208208b9800e53c62b1861829a30c30c3083461861861861861c68c30c30c30c30c30fb461861861861861861861862e68c30c30c30c30c30c30c30c318b0820820820820820820820820820824618618208208208208208208208dd800aa7c22b0820829a1041041ad0820820820859a10410410410432c208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208209186186186186186186186186186186186186186186186186186186186186186186186186186186186186186082082082082082082082082082082082082000f77004b7e2082422b081195845448408c4fa11510412102319e845441041048c08c7fa1151041041048c08c8ba1151041041041048c08ca3a1230c0ec43a10410410410410410410410411a34208208208208208208208208208208f5a1151041041041041041041041041041041041263422a20820820820820820820820820820820820820825868c544104104104104104104104104104104104104104104104104104e0c20820918ac6181da30c30c3083461861861861668c30c30c30c30c30c312b08208208242082091861820841917000a970067be03babc4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece49 : Works 130000000 400000000 2 1 2 3 8 86746801305 :=
  checked 155 0x462aaab18aab18a8762dd18ac60465631512302313e8c543b3968c5558c5630c0ec24604640d18a8820918118cf462a2082082460463fd18a87600100f08aab08ac604621d18ac6181da30231d6845441048c08c67a3151041048c08c73a10c54410410412302325e845441041041041048c08cafa3158c08c438007afc62aac62b1811887422a20918118b7422b086076104123023266845441041048c08c7fa11510410410412302325e84561040ec2082082082082091860767cd08ac2081d841041041041041041041230c30c1ad41a30c5630c30c1ad18119330017c78455584561040ed18118eb422b082076123023206841151041230231ce845441041048c08c7fa1041041041230231fe845441041041041041230232ee845441041041041041041041230c30c1ad0fa1045441041041041041041041041048c30c30c309b55e84104104104104104104104104104104121b462b1861860d68c30c30c30c2cc24604683c00897e1155611512102313e8454412302316e845441041048c08c7fa11510410410412302325e8410410410410412302328e8411510410410410410412302334e841041041041041041048c303b34e84561040ec208208208208208208208208246e8410410410410410410410410410410410410498d08a88208208208208208208208208208208208208208208261684104104104104104104104104104104104104104104104104c8d0822a208208208208208208208208208208208208208208208208209c1a3158c30c14d1861861861368c30c30c30c30c30fb08209186076d2c00e0be115561151048408c5ba1151041048408c73a1151041041048c08c8ba1151041041041048c08ca3a1041041041041048c08ca3a11510410410410410412302331e845441041041041041041041048c30c14d0fa1041041041041041041041041046ed08a8820820820820820820820820820820820931a115104104104104104104104104104104104104104104b6d08a88208208208208208208208208208208208208208208208267684115104104104104104104104104104104104104104104104104136b42082082082082082082082082082082082082082082082082082082082082082000827123158c30c306b46186186184da30c30c30c30c30e3082082091861861841bc300427f84555841048408c4fa1151041048408c73a1151041041210231fe841041041048408c7fa1041041041048408c8ba1151041041041041210232be841041041041041041230232ee841041041041041041041045cd08208208208208208208208208d1a10410410410410410410410410411d3422a2082082082082082082082082082090da1041041041041041041041041041041041233420820820820820820820820820820820820824c68c544104104104104104104104104104104104104104b0d0820820820820820820820820820820820820820820820820820820820820820820820800239c41041041230c5630c30c30c26d1861861861861961041041041041041041230c30c30c3041043ec00233c0227bc62b1860768c30c32302316e8c30c30c1042cd1861860820820871a30c30c3041041041044ad18618618618208208208208208208e9a30c30c30c30c30c3041041041041041041041263461861861861861861820820820820820820820825268c30c30c30c30c30c30c304104104104104104104104104104c8d18618618618618618618618608208208208208208208208208208209c1a30c30c30c30c30c30c30c30c30c30c3041041041041041041041041041041041000413c6186186186186186186186186186186186186186186186186186186186186182082082082082082082082082082082082082082000d078c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041041041041041041041041041041000aeb882082082082082082082461862b1861861841a30c30c30c30b30820820820820820820820820820820820820820820820918618618618608208208208208d18006a78063a78c5630c0ed1861860d68c30c30c30c2cd1861861861861871a30c30c30c30c30c3113461861861861861861862868c30c30c30c30c30c30c30c318b4618618618618618618618618618dda30c30c30c30c30c30c30c30c30c31d3461861861861861861861861861861864068c30c30c30c30c30c30c30c30c30c30c30c30c30c32ab461861861861861861861861861861861861861861861861861861867068c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30cecd1861861861861861861861861861861861861861861861861861861861861861860008578c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c300048bc618618618618618618618618618618618618618618618618618618618618618618618618618618618618618002bde30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30005c3c6186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186000e278c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c00218f18618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618004c1c4104104104104104104104104104104104104104104121041151041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041048c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c104104104104104104104100048b80181f0159ce2082082462b1811958c5630c3053461861861861668c08cefa3158c30c14d1861861841a30c30c30c30b3461861861861861861895a30237be8c5630c3053461861835a30c30c3083461861861861668c30c30c30c30c30c44d18618618618618618618618b9a30c30c30c30c30c30c30c30c30c30c7ad181180080bc62b1860768c30c14d1861860d68c30c30c20d1861861861861968c30c30c30c30c30c30c50d1861861861861861861861861863768c30c30c30c30c30c30c30c30c30c30c30c8cd1861861861861861861861861861861861861861861861861991a30230019278c5630c3053461861861068c30c30c30c2cd1861861861861871a30c30c30c30c30c3113461861861861861861861861863468c30c30c30c30c30c30c30c30c30c30c30c324b461861861861861861861861861861861861861861865868c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c33fb09186182980106bc618ac6186186184da30c30c30c30c30e346186186186186187da30c30c30c30c30c30c3143461861861861861861861862e68c30c30c30c30c30c30c30c30c30c74d1861861861861861861861861861861861861861949a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c33b308208246186186106003fbf18ac61861835a30c30c30c30c30e3461861861861861862268c30c30c30c30c30c30c50d1861861861861861861861863168c30c30c30c30c30c30c30c30c30c74d1861861861861861861861861861861861919a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c332308208208246186186186166003d1f18ac61860a68c30c30c309b461861861861865a30c30c30c30c30c3113461861861861861861862868c30c30c30c30c30c30c30c30c30c30c321b46186186186186186186186186186186186186193da30c30c30c30c30c30c30c30c30c30c30c30c30c30c32c34618618618618618618618618618618618618618618618618618619b5a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c33b308208208208209186186182082087180163fc61862b1861860d68c30c30c30c2cd1861861861861871a30c30c30c30c30c3ed1861861861861861861862b68c30c30c30c30c30c30c30c30c31bb461861861861861861861861861863a68c30c30c30c30c30c30c30c30c30c30c30c30c30c32ab461861861861861861861861861861861861861861865868c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30cd4c20820820820820820820820918618608208208208208a1801597c62b1860768c30c306b461861861861668c30c30c30c30c30c44d1861861861861861861862b68c30c30c30c30c30c30c30c318b461861861861861861861861861863a68c30c30c30c30c30c30c30c30c30c30c321b461861861861861861861861861861861861864c68c30c30c30c30c30c30c30c30c30c30c30c30c30c32ab0820820820820820820820820820820820820918618208208208208208208208d1801447c618ac61861861068c30c30c30c30c38d1861861861861861f68c30c30c30c30c30c312b461861861861861861862868c30c30c30c30c30c30c30c5cd1861861861861861861861861863768c30c30c30c30c30c30c30c30c30c30c321b0820820820820820820820820820820820820820820820820918618608208208208208208208208208243600443f1862b1861860d68c30c30c309b461861861861668c30c30c30c30c30fb461861861861861861862868c30c30c30c30c30c30c30c318b0820820820820820820820820820820820820820820820820820820820820820820820820820820820820824618618618618618618618618208208208208208208208208208208208276600405e20820820820820908aab0822a2420462dd08ac20820a61048408c99a11584103b420820a610412102335e8456104105308208209081197b4208ac20820a61041041048408cd5a1151041041041041230232be841151041041041041048c08cc7a1041041041041041048c08cbba11584103b082082082082082082082091811a53422b0820820d61041041041041041041041048c08d4da1158410414c208208208208208208208208208246046b2d08ac20820835841041041041041041041041041041048c08d89a104561041053420820835841041041041041041041041041041041041041041230c30c308300095f841045441041041041041041041041041041041041041041041041230c30c30c30c32c0022fe1158410414c2082082082082082082082082082082082082082082082082091861861861861861f600142f08208ac2082083584104104104104104104104104104104104104104104104104104104100048fc22b08208298410410410410410410410410410410410410410410410410410410410410400123f0822a20820820820820820820820820820820820820820820820820820820820820820820800251e1158410414c2082082082082082082082082082082082082082082082082082082082082082082082082000a9f8411584104106b082082082082082082082082082082082082082082082082082082082082082082082082082082000b8f8456104105308208208208208208208208208208208208208208208208208208208208208208208208208208208208002efe315104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001b2f082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000fd71041041041041041041041041048c3158c30c30c20d1861861861859a30c30c30c30c30c3ed1861861861861861862568c30c30c30c30c30c30c50d18618618618618618618618b9a30c30c30c30c30c30c30c30c10412302343e8c30c30c30c30c30c30c30c30c3041041041048c08d57a30c30c30c30c30c30c30c30c30c3041041041041230235be8c30c30c30c30c30c30c30c30c30c30410410410410412302364e8c30c30c30c30c30c30c30c30c30c30c1041041041041041230236ae8c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410412102300082f8c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410410400110f1861861861861861861861861861861861861861861861861820820820820820820820820820820800281e30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410410410410410410410410005c3c6186186186186186186186186186186186186186186186186186186186186186182082082082082082082082082082082082082000d078c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410410410410410410410400200f1861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861820820820820820820820820820820820820820820820820013978c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041041041041041041041041041041000aeb8820820820820820820820820820820820820820820820820918ac6181da30c30c308346186186184da30c30c30c30b346186186186186187da30c30c30c30c30c30c3143461861861861861861861862e68c30c30c30c30c30c30c30c30c68d18618618618618618618618618618e9a30c30c30c30c30c30c30c30c30c30c3203461861861861861861861861861861861861864c68c30c30c30c30c30c30c30c30c30c30c30c30c30ca4d1861861861861861861861861861861861861861861861979a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30cc2d18618618618618618618618618618618618618618618618618618619c1a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c33b3461861861861861861861861861861861861861861861861861861861861861861800215e30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c00122f1861861861861861861861861861861861861861861861861861861861861861861861861860009778c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c300054bc618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618002d5e30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30005f3c6186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186000ca78c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c001b8e208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208242082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082001247017a9e058c7c10b1f837827 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece50 : Works 130000000 400000000 2 1 2 2 4 156153134385 :=
  combine 69406333080 86746801305 (by decide) (by decide) piece48 piece49 (by decide)

private theorem piece51 : Works 130000000 400000000 2 1 2 1 2 247085850994 :=
  combine 90932716609 156153134385 (by decide) (by decide) piece47 piece50 (by decide)

private theorem piece52 : Works 130000000 400000000 2 1 2 0 1 249388937185 :=
  combine 2303086191 247085850994 (by decide) (by decide) piece46 piece51 (by decide)

private theorem block12 (k : ℕ) (hl : 130000000 ≤ k) (hu : 400000000 ≠ 0 → k ≤ 400000000) :
    rho k ≤ 24945/100000 :=
  from_tree 130000000 400000000 249388937185 k (by decide) hl hu piece52 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece53 : Works 400000000 1400000000 5 1 2 0 1 3277151 :=
  checked 13 0x118aaaaaaaab08aaaaaaac62aaaaaab08aaaaaaa93657d11a1155555558455555584555546b22e845555558c55584543b2b08aab08aaa298cf38e8c5555558c55556315561150ec5b94b422aac62aac22a1d8b7462aac22aa8a633d1580044b800e2f845555558455555520d18aaaaab08aab18aab18a8762dd18aab08a8762dd09a315555845558c543b16e845558c55514c67a43000a578c5555558455556115561158c08c43903422aac22aac62a1d8b7266bcd08aab08aab08a8762dcac22aac22aa8a656115555845558455514c679634e6f9c003d7c00ebb8030bf (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece54 : Works 400000000 1400000000 3 1 2 1 3 2332974053 :=
  checked 141 0x118aaaaaaac62aaaaac22aaaa35917462aaaaac62aac62a1d958c55584543b16e6bd18aab08a8765611556115545319e71c00225e315555563155558c5558c543b16e52d18aaaac62aac62b1811887462a1d967462aac62b1811a30231a68c563150ec4fa170008778c55556315563150ec5ba3155630c56302313e8c5630234604634d0ba3158c08cac62b1861829848c303b2668c570c0ac20824618618610660d18ac60468c303b461860835a1048c08c43a2f000bff8c5558c5630234604634d18ac60468c103b461820835a1048c08c43a2f422b18a87684543b20600134e00787e315561150ecac62aac62b1820768408c75a315563150ec5ba47462aac62b08118874618ac61820835a1040eca5a1158410414d1820820841a10412302313e8ad08ac2460461bd08209181189f462b0811887496001cff18aaaac62aac22a1d8b7462aac62b1811887420824204627d08ac604621d3da315563158408c43a3158c08d0811a1040ec9ba115848408c37a3150ec9bbc3000fb7004c2e014abe315555563155558c55514c73a3155558c5558c56302310e40d18aab18ac604621d18ac604621cd9b73462aac62a1d958c5558c56302310e8c54412302316e8c56302310ea4d18aab1862b181189f462b1861829841230232668c5630c30530826026c302b091861860d688d18ac60468c30c306b4604659c00329e315563158c303b46181d903462b1811a30c3053461861861068c30c14d15a1158408d18a8763ac00273c00f77c62aaab18aaa29a315563158c08c43a3150ecb3a3158c08cac618a8918118b74246181d8874618ac604627d7ba315563158c303b091811903462b186182984123023266c570c0ad18607638d082602610410bf462b1861829848c30c14ca5800643c62aac618ac604627d18ac61860a61230232368c3151041230231ce848c08c37a104c04d18618298f34208208208216684104104104104104104c04c208238e8410410410410410410410410410410410410410410410410413013602610410400104f1862b186186184184104841230c0ec4fa0f001d278c5558c5630234604634d18ac6181da30c30c308346181d9af4618ac61860a68c30c30c309b091820820d68fd18ac61861835a30c30c30c26c208242082461860a633d69a1158c543b420918618298b7462b1861829a1023206aac005afc026d7c22aac22b0820768408c75a11584103b420820a68c543b2fe84561040ed0820829a3150ed18a8768c543b48e84561040ed18a8768c543b462a1da1041041ad18a89181189f64e84561041053420468c543b462a1da1230c0ec43a1041041ad08208208208219684104104104104104112b462b186182984c04d861821a3023386001d0f08ac20468c543b420918618298b7420820821068410410410410cb420820820820820820895a1041041041041041041041041041041041041301353e8c30c30c304104104104104104104104104104104104104104104104c04d86182180042b891862a20826186086c30c10c2091861861841a4f001d378c5630c3053461861835a1023420468408d0811a1040ed0820820821368410410410410410fb420820820820820820820820820823a68410410410410410410410410410410480d18608208208208208208208208208208208208208209618410412315104104c04d86056c30c10c208209186186182082196bac007a7e30c5630c30c30c26d1861861861861871a30c30c30c30c30c3ed18618618618618618618a1a30c30c30c30c30c30c30c3173461861861861861861861861861863a68c30c30c30c30c30c30c30c30c30c30c30c30c304a4c208208208208208208208208242082082082082082082082082082082406003b2f08ac20820a684104106b08208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208006b1e315563150ed18ac61860a68c08c81a3158c30c14d86056c30c10d1861860d682d18ac61860a6c04d86056c30c10c2461861835a5f462b1861860d61041041041048c30c304109b4a68c5441041041041041041041041230c30c30c3041041044ad87a30c31510410410410410410410410410410410410412c3082422b08207684104106b462a1da1230230de8410413013085fa10410410410410e3420820820820820820820820823461048c5630c0ed186186184184104121041210c105319ea8c00475c018b380c9e78c5558c543b2b18aab18ac60468c08c69a3158408c439ff462aac62b1811a30231a68c5630c0ed1861860d684103b32e84561040ed18a87640c0021de315563158c303b420463ad18ac6181da30c30c1ad1861861841a30c30c30c10432d18209181189f7368c5630c0ed1861861841a30c30c30c26d1861861861860821f6121230230def8d09181195841048c08c4fa1230c0ec43a3158c303b420463ad89800c73c62b1811958c5630c0ed18118eb462b1860768c30c306b46186186184da30c10534e68c5630c0ed1861860d68c30c30c309b46186186186166121230230dee0d1862b1861829a30c30c1ad186186186186187184104841048c30c14c67baf462b1861860d68c30c30c309b082082082082082420820826026104110776684561040ed08209181189f420918607627d0820918618298cf42082082602610410447d18ac6181da30c305309081197f000c2f00587f18aab1862b181189f462b1861829848c08c8da3158c303b08260268c08caba3158c30c14c20826026c302b461860a682d18ac61860a61041041041041230c30c30834768c3151041041041041041048c30c30c30c2cd27a3158c303b0820820820820820820820820820820820825be84104104104104104104104104104104104104104104104104104d4c2082462b1820768c10410420d1860820820821968c30410410410410fb461861820820820820820822e68c30c30c30c304104104104104104104121b082082082462a26026c302b6186086c30c10c208208209082098098410410ef6c6002d7e00eb9e3155558c5558c543b16e8c5558c3158c08c4fa3158c08c439cb462b1811958c3151048c303b1ce8c5441041230c305322e8c5630c0ed1861860d68c30414cd78004c7c62aac62b1811887462a20918118b7420918618298b74618a8820820820918618299774208260261041041107462b1811a30c0ed186186184184121210230de97c0040de1158408d0820829a1023462a1da1230230de841230c305316e84104104109b420820820820821c684104104104104104104104104104104104104c04d80984bcc20820918ac6181d8413013082082082082090820820820820871aef00171f8c5558c563040ed08118eb462b1811a30c1041ad08246181d89f462b1860768c08c75af7422b0820829a1041230c305319e8c30c30c104104104112b42420461bdcda3158c303b461860a68c30c30c20d1861861861368c30c30c30c30438c2082082420820820820821c600146f18aab18a8768c5630c0ed08118eb462b1860768c30c14c242081d997462b186182984c302b0820820823668c561023420824204627d0820820821368c561023091824604621ca7b8b001237005cce01a23c07d3b823e1f8c5555558c55556315561150ec5ba11556315545319e90d08aab08a876563155630c56102313e8c561023460820835a3158c08c439cb422b09181186f462a1d9370008df845558c55514d18aab18ac604621d18a87659d18aab08a8768456302310e59df78009afc62aaab18aab08ac204621c81a315563158c303b460463ad18ac60468c30414d08207659d08ac2460461bd18a8764dc0022be315563158c08d18118d3462b1860768408c75a30c5630c30c1ad1861861841a30c30c30c10432d08209181189f69e8c5630c0ed1861860d68c30c30c109b46186186186082087d84848c08c37bcb42460465610412302313ec3158c303b14e8c5630234204634d8d800d13c62aac62b1811887462b1860768c08c75a30c5630c30c1ad1861861841a304105341e8c5630c0ed1861860d68c30c30c309b46186186186086584848c08c37b9b462b1860768c30c306b461861861068c30c30c30c30cb46186186186186082226104841048c30c14c67800537c618ac61861835a30c30c30c30c32c208208208208242082098098410411077c684561230230de841048c08c4fb0c5630c0ec53a1041230c305319e8410410410410438d18ac60468c30c14c24618208359af000c8f00613f18aaaac62aac62a1d8b7462aac62b186076c302b460464fd18ac604621d35a315563158c08c43a30c5448c08c5ba1230c0ec43a1041230c305319e8c5630c0ed1861829a30c105332e00152f18ac60465631512302313ec5630230ee841048c30c14c67a10410410426d0820820820820826026c04c208208e9a3158c30c14c2082460820918207633cfb8007dfc62aac62b1811887462b1811a30231a68c3158c30c306b46186186084da1048c08c43a5b462b1811a30c30c1ad18618618213610484104123040ec67b07422b18a876848c103b10e845610c0ed09081186f26eabc00545c01c9f8092a78c55556315563150ec5ba3155630c5630c0ec5ba3158c303b460463ad23a3158c08cac62b1861829a30c0ec8da3158c30c14d186186186136123040ecfba3158c08d0811a1230230de5ac002cbe3158c303b2b1862b1861861841a30c30532f68c5630c0ed1861829a30c30c30c26c2090820769cd18618a8820820820908208208419bf462b0811a1040ed0820820841a31512302313e97c004b3e315563158c08c43a3158c303b461861835a30c0eccba3158c30c306b082091861860d66ad18618a882082091861860d65dd18ac61860a61041041041041048c30c30c10410cb5368c5630c0ed1861829841041041041041041041041041048c30c30c30c1041041041045cc0023fe3158c30c14c208208208208208208208208208208208208208208208273e84561040ed0820829a10410410410b346186182082082082082082098098477c2462b1860761041230c10532c600168e00bcbe3155630c3158c08c5ba3158c303b0824604646d18ac6181d84130134604655d18a88208260261230c30532d68c5630c0ec20820820820820918618618613694d18ac61860a61041041041041041048c30c30c3042cd59a1041041041041041041041041041041041041049ed08208208208208208208208208208208208208208208208208208208209d984123158408d08207684104106b46182082082082087da30c3041041041041041143082082462a26026c302b0820824618608260262fd158006c380315f8c3158c30c14d1861861861368c30c30c30c30cb461861861861861860895a30c30c30c30c30c1041143461861861861861820820820823468c30c30c30c30c30c30c10410410410480d1861861861861861861860820820820820824968c30c30c30c30c30c30c30c30c10410410410410412ab461861861861861861861861861860820820820820820820826468c30c30c30c30c30c30c30c30c30c104104104104104104104104d4d1861861861861861861861861861861861861861820820820820820820820820820820800239e30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041041041041041040013af186186186186186186186186186186186186186186186186186186186186182082082082082082082082082082082082082000c7710410410410410410410410410410410410410410400a24f18aab08ac204621d0822b0820820d68c543b29684561040ed0820820d68c543b4246181d887462b1860768c08c75b5b4208ac20820a684104106b462a1da1041230c0ec5ba104104108342082082082082087da30c315130c3043460464ec002ede304563041041ad0811a1023420918118874208208210684104104130131ae84104104104104104104104104104104121b0918ac61860a6130c0ac2091861860d679c00423e30c5630c3053461861835a30c30c1ad1860820d68408d0820820841a30410410410410411134618618208208208208208208c5a30c30c30410410410410410410411d3082082091862a20820826186086c04c2082091861861820820871adf0017df8c5630c3053461861861861668c30c30c30c30c38d1861861861861861862568c30c30c30c30c30c30c30410468d1861861861861861861861820820823d610410410410410412104104c04d809b01308208208208e3800acb8918aab1862b181189f462b1861829a30c30c3083461860a677d1862b186186184184121040ecc9a3158c303b46186183584104121041230c305319ea2d18ac61861835841041041041041048410410410410438d71a3158c30c14c2082082082082082082082082082082082097b848c5558c5630c30534604640d1862a208246181d8ff42082461860a633d08208208208219684104104104c04d8098410410468c2462b1811a1040ed1820820d68c30c30410410438c20918ac6181d84104c54484303b14e6dc0024dc00b6b80333701191e059f7e315555563155551ad18aaaac62aac62a1d8b7462aac22a1d8b74568c555563158c08cac62b181188729e8c5558c56302310e8c31512302316e8c56102310ea4d18aab08ac62a1d89f462aac22a1d8b73f6001b0f18aaaac62aac62b18118872068c5630232b1862b860561230c0ec91a3158c08d1860768c303b29ed8d18aab1862b181189f462b1861829b01361860868c08cd5a3158c30c14c208261860861230c30c308345e8c315104104c30c10d8618218410474d18ac60468c30c306b461861821068c30c30c30410cb420824604627dc1800aefc62aac62a24604627d18ac6181d84c04d181193f462a208208261860868c30c14ccda104c04c208217e84104c04d80984104112b420820820820820820820820820820820820820820820820820826026c04d809841041041000497c62b1860768c30c30c109b461861861860821c6104848c103b10ed3c00775e3158c08cac62b0811887422b1860820d68412302310e5fd18ac6181da30c30c10426d1861861860820821f6121230230decdd1862b1861860d68c30c30420d1861861861820821f6104121041041adc9a315563158c303b460463ad18618a88246081d8ff462b1861829841041044bd18ac60468c30c106b46082602623d18a89081189f536001aae0088bc0311fc62aaab18aab18ac604621d18a87659d18aab18ac604621d18a8768c543b462a1da2f462aac62b1860768c08c75a30c54412302319e8c30c54410412302322e848c303b10e84104c04d8098438d18ac6181d848c08c81800687c62aac62b1861829a30232068c54412302316e8c543b42460461bd082082461860a639d082082098098410ef4208208208208208208208209809b0130820925a30c570c304308246081d9530012e784561041041ad0811a3150ed18a876848c303b10e8410414d08208208213684104104104104104130c0acbfa104104104104104104104104c04c23be104123158c303b6026c302b61860861041041210410410426d6b800acbc62b1861829a30c3041ad0811a1023420468408d0918607621d0820820841a10410410410432d0820820820820820820820820820823d68410410410410410410410410410410480d0820820820820820820820820820820820824968c30c30c30c30410410410410410410410410410410410410410410410410413fb0820820824618ac61860a610410410410410410410410484104104104c04c208226eebc00a05c48c5558c3158c303b16e8c5630c3053461861861068c30c306b3ee8c5630c0ed1861860d68c30c30c30c2cc209082076a8d18ac61861835841041041048410410420d11a3158c30c14d1861861861361041041041041048410410410410cb6be8c5630c0ec20820820820820820820820820820820820820820820820820827ce1048c5558c5630c0ec24604640d18ac61860a61048c08c99a1048c303b13e84104c04d8098410fb4208209809b0130820895a104104104104104104104104104104104104104104104104104104c04d8098410410400116e20918ac60468c30c10420d1861860820821968c30c30c304104104112b082091862a20820824208208208216669c002c9c010eb8042ef0159bf08aab18aab18a8762dd18aab18a8762dcac62aaab18aab18a8762dd18aab18ac604621d18618a8918118cf462b1811a10231a6bdd18aab18ac60468408c69a1158c08c439ff000d278455584561048c08c43a3150eca7a1158408d0824604621d09181186f462b18118874fe84561040ed0824604621d09181186f42098098423d0820820820821968c54412102316e0011cf18aab09181186f4208209860562fd082082098098410ef4208208208208208208208ad848c5630c0ed861821841048c304c04c47a0b000d778c5558c56302310e8c31512302316e8c5630c0ec2082460820a658d18ae186086c30c10c2082091820820821368dd08ac246181d887420820821068c56302309086082991b5b600234e00cbfe315563158c08c43a3158408c43a3158408d0820768412302310e66d18ac204684104106b420820821068c30c10410410410410450d18a876e5d18ac6181da3041053461860820820865a30c3041041041043ed186186186182082082082082082376121048c303b13e0017df18ac61860a68c30c306b461861861861668c30c30c30c10438d18618618618618208225610410410484130130820821ae00185f18ac6181da30c30c308346186186186186187da30c30c30c30c30c31134618618618618618618618ad84104104104104104104841041041041041041041045cc00401c48c5558c5630c305309181191b462b186076104c04d1811957462b186182984104104c30c10d1861829a1742082602610410d74209809b013602610410453d0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820826026c04d80984104104100071f882422b0820768410410420d1861820820820820822568c30c30c3041041041041041301308ef841048c5441041041210410410832ee001a3e00b2fc03323c62aac62aa8a656315563158408d09181186f23e8c5630232b08a87640d63a315563158c08d08118d3462b1860829a1040ec8da3158c303b461860835a30c30c10410b346186186182082087da10412302313efed18ac6181da30c30c1ad186186186085984104841048c10414c67b4f462aac20918207627d1862a20820820821f68c5630c3041ac2462a24204627cd7800417801d3f8c5558c56302310e8c3158c30c306b461860a658d18ac61861835a30c30c3083090820767dd18ac61860a68c30c30c309b0820908246181d89f5168c5630c0ed1861861841841041041041048410410410410438d97a3158c30c14c2082082082082082082082082082461861820820820820820820980984104122700099f121158c543b42082461860a633d082082602610435d0820820820820820822561041230c5630c305346186186184d84104104841041048c1301308214e54dc38007e380306f8c55584543b2b18aab18ac60468408c69a3158408d08118d34968c5630232b18ac60468c08c69a30c5441230c3041ac8ba315104104841048c30c14c67993422b0918607621d0820820841a30c5448408c5ba77000e6f8c5558c5630c0ed18118eb462a261815b0c304346181d977462b1861829b01361815841230c30c1ad05a3158c30c14c2082082098098410411e342082082602610410410453c2462b1860768c30c304109b46186186182082087d84104123158c303b0820820824208208210676c00275c00e1bc62aaab18aab08a8762dd18aab18ac604621d08209181189f420918218298b7462b18608298484c04d08118ab3460011df08ac2091811887462a1da1301346181d8c342082602610410d742082082098098410410453c2462b1861829841041048410410420ced8006cfc22aac22b0811887462b1860768c1048c08c4fa1048c30414c5ba31512302313ec3d18ac60468c103b461820835a30c30c10410410e3082461862a2082082087dbdf462aac22a1da1158c10c14d0824204621cb3a3158c303b46181d84104841041041042cd13a315563158c103b460463ad0820829a11584543b420820a6845610c30534242081da1230230de47cffb43000a9f0028fe0096dc0207780742f01973e05e49c14fb384b5ef (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece55 : Works 400000000 1400000000 3 1 2 0 1 2336251204 :=
  combine 3277151 2332974053 (by decide) (by decide) piece53 piece54 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece56 : Works 400000000 1400000000 3 3 4 0 2 90974802424 :=
  checked 121 0x8c55555556115555845558c55514c67a3155558c55514c73a73422aaab18aaaac62aa8a639d18aaaac22b18ac6181da30231d68c543b3668c5558c543b16ec9d18aaaac62b1811958c56302310e53d18aab08a8762dd618007b7c62aaaaac22b18a8765631554532668455584561023462a1d8eb422b09181186f462a1da3158c08c439e7462b1811958c56302310e53c00277e115561158408c43a11584103b42091811887462a1d9b3422b082076841048c08c4fa3150ed082461860a62dd18618ac60462ddc5a11584103b420820835a3150ed09181186f4208209809842fd0820820820820871a3158c303b08246181d933000aff8c5558c570c3043460463cd18ac6181d841230c30532968c56302346181da1040eca780045b80223f8c5558c543b2b18aab18ac604621d18ac60468c08c699ff462aac62a24604627d18ac6181d841230c30532968c56302346081da1230230de60c0021de315563158c303b460463ad18ac604684103b42460461bcc1a115848c08c37a1150ec9b8004738018af00953f18aaaac62aac22a1d8b7462aac62b0811887462b1860820d68408c8da31554535868c55584543b422b18a87627d08ac2091811887420820918618298e74618a8918118b75b68c5558c56302310e8c315c04d18118db462b181188756e001d8f18aab18a8768c5630c0ed18118eb422b0811887422b082076848c08c37937422b0811a1040ed0820820d684104104109b462a20918118b76468c561023420468410414d0820820841a30c30c10410410410410411734618618608208208208208208208dd8484c30c10d1860763cc00357e315563158c08c43a30c54412302319e841230c305316e8c5630c305346181d91b00083f004a9f18aab18ac6181da30231d68c56302310e8c5630c0ed08118eb462b1820768c10414d186082082136841048c08c4faa7462b1860768c304106b461820821068c3041041042cd1861860820820820822568c543b0008e78c5630c30c1ad1861860d68c30c306b461861860821668c30c30c30410410fb461861861820820820895a30c30c304104104104114308242091811887000f2f8c5630c0ed1861829a30c30c3083461861861861668c30c30c30c30410fb4618618618618618618608208234610410410484104130130821ae001c8f1862b1861860d68c30c30c30c30cb46186186186186187da30c30c30c30c30c30c4ad18618618618618618618618618618e98410410410410412104104c04c2082088380086fc62aac62b1811887462b1860761048c08c8da3158c30c14c20824604652d0986056c04d186182992f4209809b013082087da104104104c04c2082089ba3158c303b46186186184d841210412302313e96c0050dc02d6fc62aac618ac604627d18ac61860a68c30c306b4604665d1862b1861829a30c30c1ad1861861841a30c10535168c5630c0ed1861860d68c30c306b46186186084da30c30c30c30410e342082083580042bc618ac61860a68c30c30c20d1861861860859a30c30c30c30410e3461861861861820820895a30c30c30c30c30c30c10410410411d3462a1d800717c62b1861829a30c30c1ad1861861861368c30c30c30c10cb461861861861860820895a30c30c30c30c30c30c10410411a3082420918607627c0038de30c5630c30c1ad1861861841a30c30c30c30c32d18618618618618618618a1a30c30c30c30c30c30c30c317308208208209082082098618218ef000e9f8c5630c30c3083461861861861668c30c30c30c30c38d1861861861861861889a30c30c30c30c30c30c30c56c20820820820820820820820824208208208208209809b0130823460023cf18ac6181da30c3053461861835a30430c30c30b3461861861861861c610410410410410410410410410410410410410410410410412104104104104104104104104104104104104104104c04d8098410413830014b7123155631512302313e8c3151048c08c67a3150ed08246181d89f42082082106841041041301308220e84104104104104104104104130136026c04c2082094f84123158c303b461861861068c30c30c309b08208242082460820a633db3800ba38081678c555563155453462aac62b1811887462b18118873668c5630232b1862b860568c08c79a3158c303b09809b0c304361860868c30c14d23a3158c08d1861860d68c303b2fe00174f18aab18ac6181d848c08c81a3158c30c14c20918607652d18a8820826186086c30c10d1861860d681d18ac61860a6104104c04d86056c30c10c20820939a3158c303b461861861068c30c30c30410cb420820a6aec00551e3155630c56302313e8c5630c0ec24604640d1862a20824604639d1862a208208209181192f4261815b013461860a64bd09809b0136026104111f4208208208208209809b013602610410483d0822a20820820820820820820820820820820820820820820820820820820826026c04d8098410410400149f18ac6181da30c30c308346186186186166104121048c303b13ecdc00933e315563158c08c43a30c5448c08c5ba3158c30c14c20824604652d18a876848c08c37a1048c30c14c5ba104130136026c30c10c9ba104104c04d809b01308229e84104104104104104104104104104130136026c04c20825ce104123158c30c14d1861860d68c30c30c30c2cc208208209082082082136dec00783e315563158c303b420463ad18ac204684103b462b18118873368c561023420918618298b7420820820821668c30c5448c08c67b3b462b1860820d68c10410420d186186082082082088984121041230c105319ef7d1862b1861860d68c30c306b461861861068c30c30c3042cd1861861861820820889a30c30c30c304104104114308208242082082084d8006cfc62aac62b18118874618a8918118b7462b1861829841048c30c30c109b3868c5630c0ec261815841041048c30c30410410cb4ee84561048c30c14c5ba1041041083462b186076121023206bcc004c5c01ba380a40f03809f18aaaac62aac62b1811887462a1d967462b1811958c5630c0ed18118eb462b1861829a30c30c1ad18618299c7462b1811a10231a600127f18ac6046563158c303b46181d903462b1861829a30c30c1ad18618299c7462b1860768c30c306b46186186184da30c30c30c30c30c3ed0811b67422b0811887000ff78c5558c3158c303b16e8c3158c30c30c20d1861860d664d18ac61861835a30c30c30c30c32d1861861861861861889a30236968c3158c30c14d1861861861859a30c30c30c30c30c311308209082076e4d1862b1861861841a30c30c30c30b346186186186186187d84104104841048c303b16e00115f08ac2460461bd082082461860a639d18ac61860a68c08c81b0f00240f8c5558c5630c0ed1861860d68c303b32e8c3158c30c14d1861861861859a30c30c30c30c30c3113461861835b7b462b1861860d68c30c30c20d1861861861861871841230c30c1ada5a3158c303b461861835a30c30c30c30b3461861861861865841041230410537be8c5630c305346186186184da30c30c30c30c30c3ec20820820820824208208210600108f1862b1861861861368c30c30c30c30cb0820820820820820824208208208216600101f18ac61861835a30c30c308308208208208208208208208208208208208208208246182082082082082082082082082082090d80065fc22b082076841230c0ec4fa104104108342082082082166841041041041041041041041041041041048cd1862a261815b0c304346181d98f000e0700908f18aab18ac604621d18ac61861835a30c30c30c26d18119df462b1860768c30c306b461861861861668c30c30c30c30c38c2461861835bc7462b1861829a30c30c308346186186184d841041230c30c1ad8da3158c303b461861835a30c30c30c26c2082082091861861841b334618ac61861861068c30c30c30c30cb082082082082091861860820859ba7461862b1861861841a30c30c30c30b3461861861861865841041041041041041041048c30c10410410410444c002c5e3158c303b461861835a30c30c30c26c20820820820820820820820820820918618608208208208208208231600162f08ac20820a6104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104100066f8918ac6081da30c1041ad0811a10234246181d887420918618298b7420820821068410410410410410444d0820820820820820820820820820820824361048c5630c30530820820918618618419db00137700b89f18aab1862b181189f462b1860761048c08c8da3158c30c14c2082091811963462b1860768c30c14d1861860d61041041230234e68c5630c0ed1861829841041041048c08d07a30c3151041041041041048c08cd3a3158c30c306b08208208208208208246181da53462b1860768c30c14c2082082082082082082091861860d6bfd18ac61861835841041041041041041041041041048c30c30c30c2cdb9a3158c30c14c20820820820820820820820820820820820820820918618618618618618618a18004c3c62b1860761041041041041041041041041041041041041041041041041041041040010bf0822a20820820820820820820820820820820820820820820820820820820820820820820800251e10456104105308208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208003bbc41041048c5630c3053461861821068c30c3041042cd1861860820820871a30c30c3041041041113461860820820820820822868c304104104104104104115b461861820820820820820820820823a68c30c30c30c30c30c30c30c104104104104104104104104104c8c20820820820918ac61860a6104104104c04d86056c04c208208246186082082082087dbaf0022af00f19f08aab08ac2081da10231d6841158410414c2460464cd0822a20824604639d08ac20820a61041041230232f684561040ed0820829841041041230233ee841151041041041041230232ee845441041041041041048c08cc7a1045441041041041041041041048c08d03a1045441041041041041041041041048c08d1ba1041041041041041041041041041230c0ed1ba1158410414c20820820820820820820820820820820963a104104108342082082084da1041041041041041113420820820820820820820822e68410410410410410410410410410474d0820820820820820820820820820820820820820949a11584103b082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080032be1158410414c2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080035be315104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001caf082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082001337104104104104104123158c30c14d1861861861368c30c30c30c30cb46186186186186187da30c30c30c30c30c30c4ad1861861861861861861861863168c30c30c30c30c30c30c30c30c30c74c20820820820820820820820820820820820820820824208208208208208208208208208209186186082082082082082082602610410489c0021dc00fe3809c9712115561158410414d18a87646d08ac2081da1041053462a1da3150ecf1a11584103b420820835a3150ed18a8768c543b4be841158410414d18a8768c543b462a1da1048c30c14c5ba3158c30c14d181190300080f84561040ed0820829a1041041083462a1da3150ed18a876841230c305316e84104104109b420820820820821c68c3151041230231ce001acf08ac2081da1041053420468c543b462a1da3150ed0918607621d0820820841a10410410410b3420820820820820820895a104104104104104104104104104104104104104104c04d861821b53462a208209861821a30c0ecb5800b2fc62b1820768408d0811a1023420468408d18a87684104106b420820821068410410410410438d0820820820820820820820820820820820919a1041041041041041041041041041041041041049ed0820820820820820820820820820820820820820949a30c30c30c30c104104104104104104104104104104104104104104104104104104104104104c04c0027bc4123158c30c14c208209809b0c0ad861821841230c30c30c26d83801537c62b1860768c30c14d1820820d68410410420d0820820821368410410410410cb42082082082082087da10410410410410411134208208208208208208208ada10410410410410410410411734208208208208208208208208208dda30c30c10410410410410410410410410410410410412c346186182082082082082082082082082082082082082082098584104104104123158c30c14c2082082082082082082082082091861861861820820889ba3002c478c3158c30c30c30c2cd1861861861820871a30c30c30c30c10411134618618618618618208208ada30c30c30c30c30c30410410462d1861861861861861860820820820823d68c30c30c30c30c30c30c30c30c10410410410410412ab46186186186186186186186186186186186186082082082082082082082766104104104104104104104123158c30c14c208208208208208208208208208208208208208208209c380148b8820918aab18ac6181d89f4618ac61860a68c30c14ca5a3158c303b461861861068c30c30c309b461861835aa3462b1861829a30c30c30c30b346186186186186187d841210236668c5630c0ed1861861861368c30c30c30c30c30fb082082420918607627dd7a3158c30c14d1861861841a30c30c30c30c32c2082082082082090820820820859800423c618ac61861835841041041041041041041041041041041210410410410410410410410462c00255e3151041041041041041041041041041041041041041041041041041041041048c30c30c104104104104104104104104104104104104104104133b000ebf10412315563158c08c43a3158c30c14d1811903462b1860761048c08c8da3158c303b0820820918119634618a88208209861821b01346181d9d7426026c04d8098410447d08208208209809b013602610410471d0820820820820820820820820826026c04d80984104104b9c2082422b18a876841230c0ec4fa104104104c302b1de84104104104104104c04c208bfa30c30c30c1041041041041041041041041041049ec20824618ac61860a6104104104841041048c304104109b28eb3c00505c017f3806cb702542e0cac1c4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece57 : Works 400000000 1400000000 3 7 8 0 4 69424461775 :=
  checked 157 0x422aaab08aab08ac204621d18aaa2997f422aac22b18a87627d08ac2081da10412302313e8c543b3968c5558c543b16efbd08aab08ac204621d08ac2081da1048c08c43a3150ecd9a104561048c08c43a10412302313e8c543b462a1da93422b082076841048c08c4fa3150ed18a876841048c30c14c67a30c3158c08c5b800407c62aac62b809a30231868c56302310e7bc00609e1155610456102313e84561040ed0824604621d18a8766cd08ac2081da3150ed18a8768c543b39684561041053462a1da3150ed09181186f420918618298b7462b1860829a302320600108f08ac2081da1041041ad18a8768c543b42460461bd0820820d68410410410410cb462b18607613013460464fc002c1e11584103b420820835a1023420468c543b4246181d8874208208210684104104109b42082082082082087da104104104104104104104104104104104104104c302b59e84104104104104104104104104104104104104104104c04c262e8c5630c305308209861821b0c3043461861835a6b001c7f8c5558c570134604630d18ac6181d84c30c10d18607661d18a88261815b0c304361860861230c30c1ad21a3158c303b461861835a1040eccb80071b804a9f845558456102310e84561041041ad18a8764cd0822b0820820d68c543b462a1d9af422b0820768410414d18a8768c543b42460461bd18ac604621d95a1158410414d0820820d68408d18a876848c303b10e841230c305316e8410410420d1862b1861829848c08c99800593c22b0820829a1041041ad0811a3150ed18a876848c30c14c4fa1041041ad0820820820859a104104104104104104130132fe8c5630c305308260268c08cb78007d7c62b1820768c10414d0811a1023420468408d18a87684104106b420820820820865a104104104104104111342082082082082082082082082082082090da1041041041041041041041041041041041041263082462b186076104104c30c10d861821848c30c30c20d4d800d37c618ac61860a68c30c106b420468408d0820829a104104104104104111346082082082082082082286841041041041041041041045cd08208208208208208208208231684104104104104104104104104104104121b461861861861861861860820820820820820820820820820820820820827661041041048c5630c0ec208208208209809b01360261041049cc008dde315563158c303b460463ad18ac61860a6130c30434604661d1862a261815b0c304361860868c30c14d09a30c544104c04d86056c30c10c209186186186136a2d18a88208208208209809b01360261041230c30c30c10410e36368c5630c0ed1861861821368c30c30c30c10410fb4209181188766e003aae02227e315563158c303b460463ad18ac6181da30c30c1ad081197f422a1da1158408d0811a1230230de5ad08ac20468408d0820820d68c5448c08c4fa2f422b0811a104105342082082084da10410410410410e3461862a20918118e77c68c5630c0ed1861829a30c3041ad0811a10234204684103b420820821068410410410410438d0820820820820820820820820823768410410410410410410410410410411eb462a1d80090bc618ac61861835a30c1041ad0811a1040ed0820820d6841041041042cd0820820820820820820822b684104104104104104104104118b46182082082082082082082082082082090da30c30c30c30c30c304104104104104104104104104104104104cec209082091860762dc006c5e3158c30c14d1861860841a3041041ad18208208213684104106b461820820820820820895a10410410410410410411434208208208208208208208ada30c10410410410410410410410411d346186186186186186182082082082082082082082082082082099d8410412104c04d809b0c304323e003a6f18ac61860a68c30c30c20d1861861861861968c30c30c30c30c38d1861861861861861862568c30c30c30c30c30c30c30410468d1861861861861861861861861820820820824968c30c30c30c30c30c30c30c30c30c30c10410410410412db082082082082082082420820826026c04d809841045fc00761e30c5630c3053461861861068c30c30c30c2cd1861861861861968c30c30c30c30c30c44d1861861861861861861861863168c30c30c30c30c30c30c30c30c30c30c80c2082082082082082082082082082082082082082082082082082082422b08208298410410410410410410410410410410410410410410410410410410410410413013082082082000ae70046af08ac2081da1041041ad082082084184104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104003d1f18aab18ac6181d848c08c81a30c5441048c08c73a315104104c04d1811923462b1860761041041301361815a30233e68c5630c30530820820820826026c04c246186186106acd1862a208208208208209809b01308246186186186166b1d0820820820820820820820823168410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400194e2462b1860768c30c306b461861860821668c30c30c10410438d1861861861860820820820823161048c544c04c2082461820a654c0033dc01b0f80fb9f8c5558c56302310e8c3158c30c14d181191b462b1861829a30c30c1ad1861861841a3040ed2da3158c30c14d1861860d68c30c306b461861860821668410414d9ba3158c303b461861835a30c30c308346186186084da30c30c10410432d1861860820820871a10230009df8c3158c30c14d1861860d68c30c304109b461861820821668c30c30c304104104112b4618618618608208208208ada30c30c30c30c30410410410410411d3462a1d80083bc62b1860768c30c14d1861861821368c30c30c10410cb461861861860820820895a30c30c30c30c30410410410462d18618618618618608208208208208e9a30c30c30c30c30c30c30c30c30c10410410410410410412f30918a876002dbf18ac6181da30c30c308346186186186182087da30c30c30c30410411134618618618618208208208ada30c30c30c30c30c30c1041041041047ad186186186186186186186082082082082082496104121048c303b13e002b1f18ac61860a68c30c30c30c2cd1861861861861871a30c30c30c30c30c1044ad18618618618618618618208208d1a30c30c30c30c30c30c30c3041041047ad1861861861861861861861861861861820820820825561041041048410410420c005f1e30c3158c30c306b46186186186186187da30c30c30c30c30c30c4ad18618618618618618618618b9a30c30c30c30c30c30c30c30c30c6ed1861861861861861861861861861861901a30c30c30c30c30c30c30c30c30c30c30c32330820820820820820820908208208208209809b0c30433160039af18ac61860a68c30c30c20d1861861861861871a30c30c30c30c30c3ed18618618618618618618618b9a30c30c30c30c30c30c30c30c62d18618618618618618618618618618618618618619498410410410410410410410410410484104104104104104c04d8098468c00699e3158c30c14d1861860d68c30c30c30c2cd18618618618619610410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410484104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104130136026c04c208200104f004d2e2082462b1811958c5630c30534604640d18ac6181d841230232368c5630c0ec208209181194b462b1861829841041048c08cbda3151041041041048c08ca3a1230c0ec43a104104104104104104104104c04ce3a30c544104104104104104104104104c04d860569ed0820820820820820889a10410410410410410410410410410410412334208ac20820a610410410410410410410410410410410410410410410410410410410410410410410410410410410400177e20820918ac6181da30c30c1ad1861861841a30c30c30c10432d1861861861820821f68c30c30c30c104104112b08208208262b8605610410410f7000df700797e0440fc4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece58 : Works 400000000 1400000000 3 15 16 0 8 39808793484 :=
  checked 140 0x23155558c5558c543b16e8c5630232b18a89181189f462a1d9cb462aac62b1860761230232068c5630c3053082460464cd18a8820820918118ff462a1d800467c62aac62b1811887462b1860768c08c75a3158c30c14c2091811933462a20820918118e74618a882082082460464bd18a88208208208209181195f462b18118870010278c5558c56302310e8c5630c305309181191b462b1860761041230232668c5630c30530820824604658d18a88208208209181192f462b1860761041041041041048c303b3e68c5630c0ed1861829841041041041041041048c30c306b5ce8c3158c30c306b461860a658c0069fe315563158c303b460463ad18ac6181d848c08c81a30c5630c30530824604652d18a8820820918118ff461862a2082082091811947462b1861829841041041041048c08ceda3158c30c14c2082082082082082082461861835a834618a88208208208208208208208209186186186136abd18618a8820820820820820820820820820820931a3158c30c306b461861861861668c30c30c30c30c38d1811b030027bf8c5558c5448c08c4fa3151048c08c5ba3158c30c14c2082091811963462b1861829841041041230233268c3158c30c14c20820820820918119db4618a8820820820820820918119a74208208208208208208246181d9a7462b1860761041041041041041041041048c30c30c309b5c68c3158c30c14c20820820820820820820820820820820825ee8456104105308208208208208208208208208208208208208208208209cfa1158410414c2082082082082082082082082082082082082082082082082082080020be1041041041041041041041041041041041041041293462b1861829a30c30c30c26d1861861861861861f6104121040eda5801f7bc62aac62b1860761230232068c5630c305308209181194b462b1861829841041048c08cbda3158c30c14c2082082082460466ad1862a2082082082082460465dd18a88208208208208209181198f462b1860768c30c14c2082082082082082082461860a6b3d1862a2082082082082082082082091861861841a7f462b186076104104104104104104104104104104104abd0822b082082984104104104104104104104104104104104104104104139f420820820820820820820820820823a684104104104104104104104104104104104124b422b08208298410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410006e78918ac61861835a30c30c30c26d186186186186187184104104841230c0ec4fbdf004ba78455584561040ed08118eb422b08207612302320684561040ec208209181194b4208ac20820a6104104123023326845610410530820820820918119ab422b0820829841041041041048c08ceda11510410410410410412302331e841158410414c2082082082082082091811a3b462a1da1041041ad0820820820859a1041041041041043ed0820820820820820889a10410410410410410410410462d0820820820820820820820820820820820919a104104104104104104104104104104104104104104aad08208a882082082082082082082082082082082082082082082082082082082082082082082082082082082082082000bb71041041048c3158c30c30c309b461861861861865a30c30c30c30c30c31130820820820820820824208208208216600150e01297e104561041053420820835a1041041083420820820908118e742082082082420463fd0820820820820824204651d082082082082082082420465dd08208208208208208209081198f422a1da104561041053082082082082082082082090811a834208a8820820820820820820820820908207693d08ac20820a6104104104104104104104104104104a5d08ac20820a610410410410410410410410410410412af422a2082082082082082082082082082082082093da1158410414c208208208208208208208208208208208208261e84561040ec208208208208208208208208208208208208208208209b7a10456104105308208208208208208208208208208208208208208208209dba11584103b420820a610410410410410410410410410410410410410410410410400106f08a88208208208208208208208208208208208208208208208208209c1a10410410410410410410410410410410410410410410410410410413834208208208208208208208208208208208208208208208208208208208208208200082784104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001a0f0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820015d71041041041041041041048c30c5630c30c3083461861861861668c30c30c30c30c38c20820820820820820820820820820820820820820820908208208208208208209809b0130823d6001f8e026b3e11584103b420820835a10410410410b3420820820820821c68410410410410410444d08208208208208208208a1a10410410410410410410410462d0820820820820820820820820823768410410410410410410410410410474d0820820820820820820820820820820901a104104104104104104104104104104104104104104aad18618208208208208208208208208208208208208208208208208209c1a30c30c10410410410410410410410410410410410410410410410410413b3461861861860820820820820820820820820820820820820820820820820820820800215e30c30c30c30c30c10410410410410410410410410410410410410410410410410410410400122f186186186186186186186082082082082082082082082082082082082082082082082082082082082082082000af78c30c30c30c30c30c30c30c10410410410410410410410410410410410410410410410410410410410410410410400170f1861861861861861861861861861861861861820820820820820820820820820820820820820820820820820820820820820820820820820800389e30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041041041041041041041041041041041041041041041041041041041041041000863c618618618618618618618618618618618618618618618618618618618618618618608208208208208208208208208208208208208208208208208208208208208208208208208208208208200130710410410410410410410410410410410410410410410484104544104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104121041041041041041041041041041041041041041041041041041041041041041301308208200095f00354e02bdbc4104104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece59 : Works 400000000 1400000000 2 1 2 4 16 46876805943 :=
  checked 154 0x8c5630c0ecac62b1861829a30c30c30c10b3460820835a27462b1861829a30c30c3083461861861821668c30c30c30c104104112b42046f7d18ac61860a68c30c306b461861861068c30c30c30c2cd1861861861820820889a30c30c30c30c10410410411734618618618618618608208208208208f5a10230010178c5630c0ed1861829a30c30c1ad1861861841a30c30c30c30432d18618618618608208208a1a30c30c30c30c30c1041041041046ed1861861861861861861860820820820820919a30c30c30c30c30c30c30c30c30c30c30c10410410410410413234204600324f18ac61860a68c30c30c20d1861861861859a30c30c30c30c30e3461861861861820822268c30c30c30c30c30410410410468d1861861861861861861861860820820820824968c30c30c30c30c30c30c30c30c30c104104104104104b0c20918a87600311f1862b1861861861368c30c30c30c30c38d1861861861861861f68c30c30c30c30c30c10450d18618618618618618208208b9a30c30c30c30c30c30c30410410411d3461861861861861861861861861861820820820825268c30c30c30c30c30c30c30c30c30c30c30c30c30c30c104104104104104ecc20820909181186f001fb78c5630c30c1ad1861861861861871a30c30c30c30c30c3113461861861861861861822868c30c30c30c30c30c30c104118b461861861861861861861820820823a68c30c30c30c30c30c30c30c30c1041041048cd186186186186186186186186186186186186182082082082099184104104121048c30c14c5b800f4bc62b1861829a30c30c30c26d1861861861861968c30c30c30c30c30c44d18618618618618618618a1a30c30c30c30c30c30c30c30c30c30c30486d1861861861861861861861861861861861860824f68c30c30c30c30c30c30c30c30c30c30c30c30c304104b0d1861861861861861861861861861861861861861861861860820826d6104104104104104841041041042cc00925e30c3158c30c306b461861861861668c30c30c30c30c38d1861861861861861f68c30c30c30c30c30c30c315b4618618618618618618618618618dda30c30c30c30c30c30c30c30c30c31d3461861861861861861861861861861861861861861955a30c30c30c30c30c30c30c30c30c30c30c30c30c30c32c3461861861861861861861861861861861861861861861861861866a61041041041041041041041048410410410410410444c00ab3e3158c303b461861835a30c30c30c30b3461861861861861862268c30c30c30c30c30c30c315b4618618618618618618618618c5a30c30c30c30c30c30c30c30c30c31d346186186186186186186186186186186190da30c30c30c30c30c30c30c30c30c30c30c30c3263461861861861861861861861861861861861861861955a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30ccec208208208208208208208208208208208209082082082082082082082082602671c00bdbe30c5630c30c3083461861861861861c68c30c30c30c30c30fb461861861861861861895a30c30c30c30c30c30c3143461861861861861861861862e68c30c30c30c30c30c30c30c30c31bb46186186186186186186186186186186190da30c30c30c30c30c30c30c30c30c30c30c30c30c30c30cb6d186186186186186186186186186186186186186186186186616104104104104104104104104104104104104104104104121041041041041041041041041041041041041041041041041041301361815be30031bf8c3158c30c306b46186186184da30c30c30c30b346186186186186187da30c30c30c30c30c30c31434618618618618618618618618c5a30c30c30c30c30c30c30c30c30c6ed18618618618618618618618618618e98410410410410410410410410410410410410410410410410410410410410410410410410410410410412115104104104104104104104104104104104104104104104104104104104130136026c30c10c00263c0150b882082082082082462aac618a8918118b7462b1861829841230232668c5630c0ed1861829841048c08cd7a3158c30c14d1861860d61041048c08cfba30c5630c3053082082082460466ad18ac61861835841041041041230233b68c3151041041041041048c08cc7a30c30c5441041041041041048c08ceba3158c303b4618618358410410410410410410412302359e8c5630c30c1ac2082082082082082082082091811a9b462b1861829841041041041041041041041041048c08d65a3158c30c306b082082082082082082082082082082091811b134618ac61860a68c30c306b082082082082082082082082082082082082082082461861861060012bf18618a88208208208208208208208208208208208208208208208246186186186186580045fc62b1861829841041041041041041041041041041041041041041041041041230c30c30c30c30c3ec00285e30c3158c30c306b0820820820820820820820820820820820820820820820820820820918618618618618618618a18005e3c62b18618298410410410410410410410410410410410410410410410410410410410410400123f0822a2082082082082082082082082082082082082082082082082082082082082082082082000977841151041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040017cf08ac2081d84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001e9f08a8820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800479e11584103b08208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208005b3e1041151041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000b63882082082082082082082082082422b08119584561040ed0820829a10232ce84561040ec209081191b4208ac20820a61041210232c6841158410414c208209081197b422b082082984104104121040ecd5a1045441041041041044ad08208a8820820820820822b684104104104104104112b4208a88208208208208208208c5a1041151041041041041041041046ed08ac2081d84104104104104104104104121f4208208208208208208208208208208f5a3151041041041041041041041041041041041041293420820820820820820820820820820820820820820955a10410410410410410410410410410410410410410410412f34208208208208208208208208208208208208208208208208264684104104104104104104104104104104104104104104104104104104104104f8d0820820820820820820820820820820820820820820820820820820820820820820800221e1041041041041041041041041041041041041041041041041041041041041041041041041041041000503c2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000b8784104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001a0f0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800401e10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400272f0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820015d7104104104104104104104104104104104104104104104104123158c303b461861861068c30c30c309b461861861861668c30c30c30c30c30fb461861861861861861862868c30c30c30c30c30c30c30c5cd18618618618618618618618618d1a30c30c30c30c30c30c30c30c30c31d3461861861861861861861861861861864068c30c30c30c30c30c30c30c30c30c30c30c30c98d1861861861861861861861861861861861861861949a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32f3461861861861861861861861861861861861861861861861985a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3383461861861861861861861861861861861861861861861861861861861867668c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c300042bc61861861861861861861861861861861861861861861861861861861861861861861861800245e30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c0012ef186186186186186186186186186186186186186186186186186186186186186186186186186186186186000a978c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30005abc6186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186000be78c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c00194f1861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861800371c41041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041048410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400260e02f83c0bbc7824c87 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece60 : Works 400000000 1400000000 2 1 2 3 8 86685599427 :=
  combine 39808793484 46876805943 (by decide) (by decide) piece58 piece59 (by decide)

private theorem piece61 : Works 400000000 1400000000 2 1 2 2 4 156110061202 :=
  combine 69424461775 86685599427 (by decide) (by decide) piece57 piece60 (by decide)

private theorem piece62 : Works 400000000 1400000000 2 1 2 1 2 247084863626 :=
  combine 90974802424 156110061202 (by decide) (by decide) piece56 piece61 (by decide)

private theorem piece63 : Works 400000000 1400000000 2 1 2 0 1 249421114830 :=
  combine 2336251204 247084863626 (by decide) (by decide) piece55 piece62 (by decide)

private theorem block13 (k : ℕ) (hl : 400000000 ≤ k) (hu : 1400000000 ≠ 0 → k ≤ 1400000000) :
    rho k ≤ 24945/100000 :=
  from_tree 400000000 1400000000 249421114830 k (by decide) hl hu piece63 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece64 : Works 1400000000 6000000000 5 1 2 0 1 3222962 :=
  checked 12 0x422aaaaaaaac22aaaaac22aaaa35958455555584555555549b28ea7d08aaaaaaac22aaaaac22aaaa35917422aaaaac22aac22a1d95845558c55514c679c7422aaaaac22aaab08aab08a8762dca5a1155558455584543b16e845558455514c67a430008c7001cbf08aaaaab08aaaac22aaaa358ff422aaaaac22aac22b08a87627d08aab08a8762dcfda1155558455584543b16e845558455514c67a43000a27845555558455556115561158408c43903422aac62aac22a1d8b7266bcd08aab08aab08a8762dcac22aac62aa8a656115555845558c55514c679634e6f9c003d7c00f1f8031b7 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece65 : Works 1400000000 6000000000 5 4 6 0 3 553763904 :=
  checked 141 0x118aaaaaaac62aaaaac22aaaa35917422aaaaac22aac22a1d958455584543b16e6bd08aab08a8765611556315545319e71c00225e11555556315561150ecac22aac22a1d8b735e845558c55584543b16e8c5558456102310e84543b2ce84555845610234204634d08ac204621cff8004ebc62aaab18aab18a87684543b2368c5558c56102310e8c56302342081da1040eca7a1158408d08118d36ee8c5558c563023460468408c8fa3158c08d1811a30c10530908119b3462b1811a3023082082420820a66bd08ac20468408d0820829a1048408c439ff000eef84555845610234204634d08ac204684103b420820a68412102310e85d08ac22a1da1150ec818004bb8024678455556115561150ec5ba1155611584103b420463ad08ac22a1d89f45e845558456102310e8411584104106b42081d94b422b0820829a1041041083420824204627d15a115848c08c37a10412102313e8456102310e92c0039fe3155558c5558c543b422a1d91b462aac62b1811887420824204627d08ac2081d89f526845558456102310e845610234204684103b26e84561230230de84543b26ef0c0042bc013eb805cdf8c555555845558c5558c543b16e8c55584543b16e84d08aab18aab18a8762dd08ac62a1da3158c08d18118d3422b0811887496845558456102310e8456102310e6cc002c1e11556315563150ed18a87646d18aab18ac60468c08c69a3158c08c2090811903422b08118876568c5630232b18ac6181da30231d68c5630c3053082420464cd18ac61860a6104104121041041ace1a3158408d0811a1041041ad08119b3000daf8455584561040ec4fa1158408d08207684104106b420820a67ed08ac204684543b1d600114e00863e3155558c5558c543b16e8c5558c5630234604634d08a8766cd18aab18ac604621d1862b861821a30232168c5630c0ed8605610412102330e8c56102342081da1040eca780055fc62aac62b186076c30c10d1811957462b1861829b0c3043091811987462a2602610410484103b2a6841041041042cd08ac20468410414c2420820a665c003cde3155630c56302313e8c5630c305360268c08c9fa30c544c04d860568c08ca3a1230230de841048c30414c67a10410410410b3420820820820820820820820823468410410410410410410410410410410410410410410410410410410410413cb462b0811a1041041ad08208208418410484123040ec4fad7001e3f84555845610234204634d08ac20468410414d08207659d08ac2081da1041041ac24208208359df422b0811a1040ed0820820d6104104841048c30414c67ad7422b18a876841048c30414c67a3158c10414d0811903586002b4e015bbe1155611584103b420463ad08ac2081da1041053462a1d97f422b0820768410414d082082460462dd18a8768c56302310ec3d08ac2081da3150ed18a8768c543b62b809b013618608643d18ae1860868c08c7980041fc22b0820829a1023462a1da3150ed8ac6181d88f426026c04d8618219074208209809b01360261137420820820826026c04c20822e68c5630c0ed1861829841048408cd7800887c22b08207684104106b420468408d0811a3150ed082461860a62dd082082602629d0820820826026c302b25684104104104104c04d809845cd0820820820820820820820820820820820820824f684104104104104104104104104104104104104104104104104104104104ecc24618a882082082090820820d663c007b5e1158410414d0811a1023420468408d0811a1040ed0820820821368410410410410410fb42082082082082082082098099974208208208208208208208209809b0c0ad0da104104104104104104104104104104104104104c04c2097384104123151041041041041041210410410426d03800e23c22b0820829a1041041ad0811a1023420468408d08207684104104109b420820820820821c68410410410410410fb420820820820820820822868410410410410410410410410410410480d0820820820820820820820820820820820919a1041041041041041041041041041041041041041293082082082082082082082082090820820820820820820820820820820901801247c62b1861829a30c30c1ad1861861861368c30c30c30c2cc2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082001da784563150ed18ac60468c08c69a3158c08d18118d3462b1811a3023461820a68408ccda3158c303b461860821061048408ce3a3158c08d1811a30c30c1ac2082090820768ad1862b1861860d61041041041048410410420d29a3158c30c306b082082082082082082082090820820820820871b43461862a208208208208208208208208208208208208258610484561040ed0820820d68c543b618ac604623d0986056c30c10c208225684130136026c04c208208a7a104104104104130136026c04c208208241e10484561040ed082082082136104104841048410414c67abb0014cf00718e03833e115561150ecac22aac22b0811a10231a68456102310e7fd08aab08ac20468408c69a1158408d08207684103b29e84561040ed18a87640df9a115561158408d08118d3422b0811a104105342082082082166841048c08c4faa7422b0820820d68410410420c20909181186f48684115841048c08c4fa1048c303b13e8c563040ed08118eb5ee0026af08aab08a8768456102310e84561040ed0820820841a104105338e84561023420820a68410410420d082082082085984848c08c37b3b422b0811a1023420820a684104106b08208242082461860a633d9da3158c303b461861835a30c30c10410b3461861820820821c61041041041041048410410410410438c0028be11584103b4209860568c08c6da1048c303b13ec5441048c10414c77a104c04d809841041041143422b0820768410414c2420465fc0034bc0167fc62b1811958c56302346181da30c0eca7a3158c08d1861860d61210232fe8c3158c30c14d1861861841841210233ee8c5630c3053461861861061041048408d07a3158c30c14d186186184184104104104121041041ad5ba30c5630c30c1ac208208208208208242082082084dab3462b186076104104104104104104104104104104104104b7d08208208208208208208208208208208208208208208208208209a98410484561040ed0820820841a10410410410b34208208208208208222684104104104104104104104104130136026c04d861821adb082082082462b1811a3023082082082082082098a8820820820869ad70013ef007bbf18aaaac62aac22a1d8b7462aac62a1da3158c303b420463ad08ac204621d3da1158c543b462b1811a30231a68c5630c0ec209081191b462b1811841041210410532c68c56102342081da1041053420820a678c0033be315563158c08c43a315c30c10c24204642d18ac6181db0c3043082090820766dd1862b809b0c0ac20820824208208210681d0820820820820871a1158408d0811a1041041ad082082082136121230230deb6c0052be1158408d0820829a1041041083462a1db158c08c3bb15c04d18618298e34209809b013602611074208209809b013602610453d082082082082082082082082082082082091984104123158c08d1860768c30c30c309b08208208208208209862a20820820820881be3001a5f8455584561040ed08118eb422b0811a1041041ad0820829a3158c303b420463ad55a1158410414d0820918618298cf42082082082082087da1210230dedad08ac204684103b420820835a10410410410b342082082082082087d84104104c31510410410410440c00291e315561150ed08ac2081da10231d68c561040ed08208298484103b32e8c563023461860a61041041041210410410410410e356e84561023420824604627d08208208213684561023090824204621ca7b8b00143f005f0e01d89c082a382728f (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece66 : Works 1400000000 6000000000 3 1 2 2 9 1792909693 :=
  checked 109 0x422aaaaac22aaab08aab08a8762dd08aab08aaa298cf4868455584543b2b08aab08a8762dd08aab0822b081189f422b0811a1041041ad09181186f36684561230230de84543b26e00115f08aab18aaa29a115848c08c37a1150ec9ba315561150ed08ac204621cb3bbf00148f8455556115561158408d08118d3422b08118873fe8455584561040ed08118eb422b08207684103b20684561230230de8c543b26efcd08aab08ac20468408c69a1158408d08118d3422b0811a1040ed082082082136841048c08c4fa77422b0820768410410420d082082082082196121230230debbd09181195848c30c14c24604640d08246081d89f422b0811a10231a6ddc005d1e115561158408d08118d3422b0811887422b08207684104106b420820a66bd08ac20468410414d0820820841a10410410426c242460461bd91a1158408d08207684104106b42082082082086584104c5441230c30531aeeed08ac204684103b420820821068c10410410410410444c20820820820824261815b01308208208228600145f08ac2081da10412302313e84123040ec4fa10412104105319ec5701360261041041044cd08ac20468410414c24208208359af000cb7005caf18aaaac22b18a8768c543b2068c5558c543b462b1860761210232068456102310ea4d18aab18ac604621d1862a2460462dd18ac61860a6c30c10c209081199f42082420820a633d08ac2081da1041053420820a665c00331e3158c08cac62b861821a30231e6848c08c37a3151301361815b0c304361860861048410414d33b0c5441041042ed0820820820820820820820823168c561023420820a61041210410484303b19e90c004f3e115561158408c43a1158408d08118d3422b08207684104106b420908118873c68456102342081da1041041ad08208208208598484104121040ec67b6b422b08a8768484103b10e84561040ed09181186f26eabc0053bc0201f80954f845558c55584543b16e8455584543b16e8c55584543b422b0811a1040ec75a11584103b420463ad6fa115561158408c43a1158408d0820820d684103b2fe8456102342081da104105342082082084d848408d47a1158408d0811a1230230de5ac0037be115561158408d08207684103b29e84561023420820a68410410420d0820829a2b462b0811a1040ed0820820d6104121040ed15a3158c303b46186182084d841041041048410410420d5ba1158408d0820768410410420d18a89181189f4be002f6f18aab18ac60468c08c69a3158c08d08118d3462b1811a3040ed08207653d18ac6181da30c3041083461861820821668408d39a3158c08d1861829a30c30c30410b3082090811a73462b1811a30c30c30830820820908207683d18ac61860a68c30c30c20c208208208208242082082084daff462b1860768c30c14d1861860d610410410410410410410410410484104104104104c04c208a78004d7c62b186182984104104104104104104104104104104104104104104104e7d08ac2081da10410534208208208216684104104104104104104104118b0918ac60468c303b0820908207665c002c1c01d2fc62aac62b1811a30231a68c5630c0ed1861860d68c303b32e8c3158c30c14d1861861841848408cefa30c5630c3053082090811963462b1861860d6104104121040ecd5a3158c303b4618618358410410410410484104106b53e8c5630c305308208208208208208242082082084da9b42082082082082082082082082082082082082093da10410410410410410410410410410410410410410410410410410410413b3082422b0811a1040ed0820820d68410410410410cb420820820826026c04c22861041048c5630230820820820908208208419db000c87006d3f0822b0820820d68410410420d0820820820821968410410410410438d0811a1023420468408d0811a1040ed0820829a10410410426d0820820820821968410410410410410410410410410410410410498d0820820820820820820820820820820820820824f68410410410410410410410410410410410410410412ab42082082082082082082082082082082082082082082096da10410410410410410410410410410410410410410410412f34208208208208208208208208208208208208208208208208264684104104104104104104104104104104104104104104104104104136b42082082082082082082082082082082082082082082082082082082706841041041041041041041041041041041041041041041041041041041041041041041040011cf0820820820820820820820820820820820820820820820820820820820820820820820820820820009d784104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104100063bc20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800395c410410410410410410410410410410410410410400ec1f08aab08ac204621d0822b0820820d68c543b29684561040ed0820820d68c543b618ac6181d8a7462b1860768c08c75b7b4208ac20820a684104106b462a1da104c30c10d18607642d082602610429d0820826026c04d8098410459d18ac60468c30c14c209081197f000e078411584104106b420468408d0824604621d0826026c04d86182191f4209809b013602610447d0820820820820826026c04d809841047dc2462b1811a30c3053082082420820a677c0047fe1158408d0811a1041041083420820820820865a104104104104104c302b29e84104104104104104104c04d809b0c304344e1041041230c544104104104104104841041041042cd1b800913c22b0811a1040ed0820829a10410410410b3420820820820821c684104104104104104112b420820820820820820820820823468410410410410410410410410410411eb082082082082082090820820820820820820822b6002c3e2462aac62b1811a10231a68456102310e84561040ed0820820841a104105338e84561023420820a68410410420c20908207690d18ac20468408d08207684104106b08208242082461860a633d91a3158c303b46181da30c30c30834618618618616610410410410410484104c04d80984104112b00099f8c5630c30530820820820820820820820820820820820825ee12315563150ed18ac61860a68c08c81a30c570c3043082420464ed18ac61860a6c30c10d861821841048410414d29b1510410410410d34208208208208208208208ad848456102342081da1041053420820820820865841211584103b0820908242081d89f35e00118e0068bc01f7780971703644f18aaaaab08aaaa8d68455556315561150ed08a87646d08aab08a8762dd47a315561150ecac62aac22b0811887422b08118873668c55584543b462b1811a102342081d937462b1811a1023090811937422b081188700084f8455584561150ec4fa115563150ec5b9fb00129f8c55584543b2b18aab18ac60468408c69a1158408c439ff462aac62b1811a30234204647d18ac60468c303b0824204659d08ac20468408d0820764dc00245e315563158c08d18118d3462b1811a30c0ed1811937462b1811a3023461860a61048408ce5a3158c30c14c2082082420820a66ad1862a20820820820908208208213675d08ac204684103b420820835a10410410426d08209081189f616002eaf18aab18ac604621d18ac60461230231d68c5630c0ec209081191b462a2082082090820829947462b1861829841041041041041210410410410b35068c5630c0ec2082082082082082082082090fa1041041041041041041041041041041041041041041041041041041383422b08207684104106b420820820820865841210484103b13ec7c00859e1158408cac22b0811887422b0820829a1048c08c43967422b0811a1041041ad0820820820859a1041041041041043ed09081186f76684561040ed0820820d68410410410410cb082090820820841b1b462aac62a1da3158c303b420463ad18ac60468c30c14c20908207665d18ac60468c30c14c20820822f684561023420820835a1041041ad08a89081189f4ee001f3e00913c0376bc62aaab18aab18ac604621d18a87659d18aab18ac604621d18ac6181da30c305361860868c08ce9a3158c30c14d86056c30c10d861821a302345e8c5630234204634c00329e315563158c303b460463ad1862b809b0c0ad181192f461862a26026c302b61860868c08ce5b0c5448c303b17e84104104109b462b1811a1040ec24204653c003ebe315563158c30c14d1811903462a260268c08c6da3158c30c14c26026c302b460466ad8a89181188f62a2082461860a63bd0820820820821968410410410410410410410410410410480d18ac60468c10414c208242081d9af00163f84561041041ad0820820841a3150ed18a876848c303b10e84c04d860562cd082098098410bf420820820820820820822868410410410410410410410410411bb0820918ac60468c08d1861829841041041041210410410426d69800b4bc22b0820820d68408d0811a1023420468408d0918607621d0820820841a10410410410432d08208208208208208208a1a104104104104104104104104130133be841041041041041041041041041041041048cd0820820820820820820820820820820820820820820820820820820820820820820820820820820820800299c41041041230c5630c3053082082082082082082082082420820980984104104113775e00517e2462aac22b0811887422b0811a104105342081d967422b0820768410414d08208208213684104106b4e68456102342081da1041041ac208242081da2b462b1860768c304106b461860820821661041041041210410410836c68c5630c3053461861835a30c30c30834618618618216610410410410410484104c04d8098410444c0027fe3158c303b08208208208208208208208208208208208208208208208208209f38412315563158c303b61860868c08caba3158c30c14d861821b0c30434604676d18a89809b0c0ad86182184121040ecf1b151041041042ed0820820820820871a1041041041041041041041041041041041041041041041041041041041041041000413882422b0811a1041053420820820821668410410410410438c2082462b1811a3040ec2082082420820820821668fc002cdc01263804ec70191ff08aab18aab18a8762dd18aab08a8762dcac62aaab18aab18a8762dd18aab18ac604621d18618a8918118cf462b0811a10231a6bdd08aab08ac204684103b1d68456102310e85c00355e115561158412302310e8c543b29e845610234209181188742460461bd18ac204621d3fa11584103b4209181188742460461bd862a208211684130c3043082082088fa3158c08d08118412102329e00156f08ac2081da1041053462a1db0c56302311e8410410420d0826026c04c20820889a104104104c04d809b01308208208e3848c56302346181d8410412104105338e00205f08aab08ac204621d18ac60468408c2420464dd18ac604684103b0820908208299af462b1811a30230820820824208208210683d08ac20918207627d0820820841a3158408c2420820a646d7980098f8038ff845558456102310e8456102310e8456102342081da13013460462acdfa1158408d0820820d68410410420d0820820820980984111f462b1861829841210232660011af08ac20468410414d0820820841a1041041301361860864ad08208208208208208208209809b013082436123158c30c14d8618218410484103b39e001d5f08ac20468410414d0820820821368410410410410438d082082082082082082256104104104841041041042cc002c9e3158c303b461861835a30c1041ad0811a102342081da1041041083420820820820820820895a10410410410410410410456c20820820820820820820908208208208208208208208b98009338918aab18ac60468c08c69a3158c30c14c24604646d18ac6181d841048408c99a3158c30c14c20820820908208299c3462b1861829841041041041041041047bd0820820820820871a10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400206e20908ac2081da1041041083420820826026c04c20895a10410410410410410410411730820918ac60468408c20820820908208208213689c00369c018cf80718f845558455514cac22aac22b0811a1210230de47d18ac2046561150ec81ac7422aac22b0811a10231a684561040ed08207640d08ac204684103b420820821068410410410410cb420824204627da9a1158408d08207684104104109b42082082082082087d841210412104105319efed18aab18ac604621d18a89181189f462b186076104121040eca5a30c570c304308208208229e84561041053420820821068412102310e84c00379c01167c22aac22b0811887422b0811a1041053420820a65fd08ac204684103b420820835a10410410426c242081dabf422b0811a1040ed082082984104121048c303b13ea3d18ac60468c303b461861835a30c30c30c30432c208208208208242082098098410411070008f78c5630c30530820820820820820820820820820908208208208208208260261041041047dc0024fc484561041053462a1da3150ed0820918618298cf426026c04c2082087da104104c04d809b01308208208cb841048456102342081da10410410426c208208242082082420820821064bdbf80094b8037a78455584543b2b08aab08ac204684103b1d6845610234204634d31a315561158408c43a1158408d0820763ad18ac60468408c2090820820d665d18ac60468408c2082090820918208298cf45684561048c103b13e8410410420d1822a242081d8cf54e0023ef18aab18ac604621d18ac60468c303b420464dd18ac60468c08c208242081d97f462b1811a30c3053082082420820a677d18ac61860a610410410410410411bf4208208208208208208958484561023420820835a10410410410432c20820918ac60468c303b08208208242082082084da3f0009af003a5f08aaaac22aac22a1d8b7422b09181186f420824204627d0820908208298cf422b0820829848412102310e5fc0021de1158412302310e848c08c37a1048c303b13e841041041042cd08209809b01308208208208b9848c5610234608208358410410484104104109b4ae001d6f08aab08ac204621d08ac2081da1041041ad082460860a62dd08a89081189f5b684561023420468410414d082082082085984123158c30c14c20820824208208210676c0022fe115561150ed08ac20820a68412302310e59d08ac204684103b082090820820820859a0f422aac22b0860768408c75a1041053422b18a8768410414d08ac20820a6848c103b42420461bc8f9ff68600153e00513c0133f80425700f48e0379fc0cebf82f257 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece67 : Works 1400000000 6000000000 3 1 2 1 3 2346673597 :=
  combine 553763904 1792909693 (by decide) (by decide) piece65 piece66 (by decide)

private theorem piece68 : Works 1400000000 6000000000 3 1 2 0 1 2349896559 :=
  combine 3222962 2346673597 (by decide) (by decide) piece64 piece67 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece69 : Works 1400000000 6000000000 3 3 4 0 2 90988152200 :=
  checked 121 0x21155558c555546b2b08aaaac22aac62aa8a633d18aaaac22aa8a639d39a1155558c5555631554531ce8c555561158c5630c0ed18118eb462a1d9b3462aac22a1da1150ec8db8b462aac22a1d958c5558c56102310e8456102310e6cd08aab08a8762ddc58008e3c62aaaaac22b18a87656315563150ec5b997422aac22b0811a3150ec75a115848c08c37a3150ed18ac204621cf3a315563158408c43a1158408c439b3000aa7845558456102310e84561040ed09809a30231568c543b3ae84561040ed08209181189f462a1db0c3151230c30531de8c563023461860a68408ca780045bc22b08207684104106b462a1db0c56302311ec570c0ad861821841044cd0826026c04d80984104114f462b1811a30c0ec2090811967000d678c5558c5630234204634d18ac60468c08c2420464dd18ac60468c303b08242081d97f422b0811a102342081d937000b6f00534f08aab18aab08a8762dd18aab08a8768c563023420468408c8fa1158408d08118d35f68c5558c5630234204634d18ac60468408c2420464dd18ac60468c103b08242081d97f422b0811a1040ed09081186f30600180f08aab08ac2081da10231d68456102342081da1210230de60d08ac2420461bd08a8764dc00239c00f7f8059e78455556115561150ec5ba115561158408c43a11584104106b4204646d18aab18a8762dd93a115561150ed08ac204621d08ac20820a684104106b420468412302310e84104c04d186182990b4618a8918118b70008b78c5558c56302310e8c5630c0ec24604640d08ac204621d6f800923c22aac22a1da11584103b420463ad08ac204621d08ac2081da1230230de4dd08ac20820a68408d0811a1040ed0820820d684104c04d8098438d18ae18608612302321600121f08ac20468408d0820829a104104108342082082082082098618219674208208208208208260261045fc2420908207627c00309e315563158c08d18118d34618ae1860861210232468c5630c0ed86056c30c10c208242081da0b422b0820829a1040ec8d800613802b278455584561040ed08118eb422b0820768408d0811937422b0811a10231a68456102342081da1041041ad08209181189f48e84561023420468410414d0820820d68410410410410438d18a876d4d08ac20468408d0820820d684104104109b420820820820821c684104104104104104130132ce1048412102310e00169f08ac20468410414d0820820841a10410410410b342082082082082087da1041041041041041041041041046ec2082082098a882082082176001c1f08ac204684103b420820835a10410410410410e34208208208208208222684104104104104104112b420820820820820820820820820820820824661041041041041048410410410410438c004b9e315563158c08c43a3158c303b61815848c08caba3158c30c14d860561048c08cc3a3158c303b082082082090820820d676d0820820820859a1041041041041041113422b0811a1041041ac20908209081189f426002a2e015dfe115561158408c43a11584103b420463ad08ac204621d08ac20468408c69a1158408d0820768410414cb3a11584103b420820a684104104109b420820835a73422b0811a104105342082082084da10410410410410e3420820820820820820895848c543b0009478456102342081da1041041ad0820820820820871a1041041041041041044ad08208208208208208208208208d184130c570c304346181d913000e2f8456102342081da1041041ad0820820841a10410410410410e342082082082082082082286841041041041041041041045cc208208208262b809b01308208758007fbc62b0820820841a30410410410b3461820820820821c68c10410410410410444d1860820820820820820822b68c30c10410410410410410410468c2082082082082082082082090820820820820820820822b600297f18ac6181da30c3053461861835a30c30c30c30b3461861861861861c68c30c30c30c30c30c312b08208208208208208208208208208208208208208208208242082082082082082082082082082082082082082082586002b5e2462aac62a24604627d1862a260268c08c79a3158c303b0820824604652d18ac61860a61041041041230c0ece1a30c3151041041041041041173420820820820821c6841041041041041041041041041041041048cd08208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208003d1c484561041041ad082082084184104121230c3053082082420820a65edbf8016578092bf8c5558c543b2b08ac62a1da3150ec81a315563158c08c43a3158c08d1811a302323e8c5610234204634da3a1158c543b462b1811a30234604647d18ac60468c303b09081194f4618ac61860a610410484103b3268456102342081da1040eca7800693c22b18a8768c5630234604634d18ac6181da30c0ec24604659d18ac60468c30c14c209081197f462a2082082090820829947462b1861829841041041041041210410410410b350684561023420820a6841041041042cd0820829a5b0016e78c5558c3158c08c4fa3158c303b0918119034618a8820918118e74618a88208208242081d947462b186182984104104104121041041ad05a3158c30c14c2082082082082082082082091ba10410410410410410410410411a34208208208208208208208208208208208208208208208208208208209cda1158408d0820820d68410410420c2082426026104121040ec85b430024af8c5558c56302310e8c31512302316e8c5630c305308209181194b462b1861829841041048c08cbda1230230de8c3151041041041041048c30c14cdfa10410410426d0820820820820871a1041041041041041041041041041041041041049ec2082422b0811a1041053420820835a10410410410432c208208209082082082136f7c0081fe1155611584103b420463ad08ac204684103b462b181188733684561041041ad0811a1048c30c14c5ba10410410410b3461862a24604633de7a1158410414d0820820841a1041041041301308838412315c30c10c20820908208299830008df845610234204684103b420820835a10410410410410e342082082082082082602653c2082091862b809b0c0ad861821841041041047dc00367e315563150ed18ac20468408c69a3158c08d18207612102329e8c563023460468c30414c2082420820a684d18ac6181da30c0ec208208208242082082084da6f422b082461820a62dd0820820841a31584103b0908207646d85800b33803d3f01698e07a47e3155558455584543b16e84555841158408c4fa1150ecbfa3158408cac22b0811a10231a68456102310e84543b55e84555841158408c4fa1158408c43a1158408d08118d3422b0811a102342081da1041053366845610410534204640c002e7e115563158408d08118d3422b0811887422b0811a102342081d937422b0811a1040ed0820829a10410533c684561040ed0820820841a10410410426d0820820820820821f68408dbfa1158408c438009c3c62aac618ac604627d08a8768456102310e84561040ed08207640d08ac2081da10410410834208208359df422b0811a1023420820821068410410410410cb090811ad7422b0811a1040ed0820820d6841041041042cc208209082076c7d08ac204684103b42082082106841041041042cd0820820820820821f610410412104c04d18607636c00289e1158410414d0820820d68408d09181186f4209809b013461860a64bd18ac61860a68c08c818004b3802c478c5558c56302310e8c5630234604634d08a8768456102310e845610234204634d08ac204684103b4208208210684104106b4568456102342081da1041041ad0820820820859848408d5fa1158408d0811a1041041ad0820820841a10410410410410e308242046e6d1862b1861860d68c304106b4204684103b420820835a10410410410b342082082082086584104121041053000ad78c3158c30c306b46186182084da30c30c30410410e346182082082082087da30410410410410411130820820820824208209860562fc0035fe30c5630c305346186186084da30c30c10410432d186186182082082088984104104104104104841041041042cc002d3e3158c30c306b461861861068c30c30c30c30cb0820820820820820820820820820820820820820908208208208208208209809b0136026104123f000ebf84561041053420820835a102342081da1048c303b13e84c04d809b013618608650d0826026c04d80984111f4208208208208208208208209809b01360261041287462b1811a30c0ec208242081d9970013cf00c78f18aab18ac60468c08c69a3158c08d18118d3462b1860768408c75a3158c103b42081da1040ecb3a3158c103b460820835a30410410410b3461820820820821c684104106b75e8c5630c0ed1861860d68c304106b461820821068c3041041042cd1861820820820821f61048408c00277e3158c30c14d1861820d68c30c104109b461860820820865a30c30410410410e3082082420460012ef1862b1861860d68c30c10420d1861820820859a30c30c10410410e308208208242081d80046fc62b1861860d68c30c304109b461861860820865a30c30c1041041043ec2082082082090820820d60013ff18618ac61861861068c30c30c30c2cd1861861861861961041041041041041041041210410410410432c002a1e3158c303b461861835a30c30c30c26c2082082082082082082082082082090820820820820820822560014af18ac61860a68c30c306b082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000dd71211584103b420820835a102342046848c303b10e841230c305316e84130136026c30c10c8fa104104104130136026c04d8618219d34208208208208209809b013602610477c20918ac60468c30c14c2082082420820835a0f00161f00ec9f18aab1862b181189f462b1860768c30c30c20c2460466bd18ac61860a68c30c30c20d1861861861361048c303b5768c5630c0ed1861829a30c30c1ad1861861861361041048c30c14da7a3158c303b461860a68c30c30c309b082082082461861835b03461862b1861861841841041041041048408d1da3158c30c306b08208208208208208242081da53462b1860768c30c14d186186186136104104104104104104121041041add5a3158c30c306b461861861061041041041041041041041041048410410410410cb00083f8c5630c30534618618358410410410410410410410410410410410410410413eb462b1860768c30c306b0820820820820820820820820820820820820820820820820820820800255e30c5630c30c1ac2082082082082082082082082082082082082082082082082082082082082082082000a3f8c3158c30c14c2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000eef1041041211584103b420820a684104106b420468408d0811a1023420468410414d0820820d684104104109b42082082082082087da1041041041041041041143420820820820820820820820820823a684104104104104104104104104104104104104104104104104c8c20820820820918ac61860a61041041041041041041048410410410410438d898010d38083578c5558c5630c0ed18118eb4618ac61860a61230232668c3151041230231ce8c5630c305308208209181197b462b1860768c30c14c20820820918119f74618a882082082082091811977462a20820820820820824604663d1862a20820820820820820820824604681d1862a2082082082082082082082082460468dd082082082082082082082082082091860768dd18ac61860a61041041041041041041041041041041230c30c1ada1a3151041041041041041041041041041041041048c30c30c20d93a30c5630c305308208208208208208208208208208208208208209aba3151041041041041041041041041041041041041041041041041041383462b1860761041041041041041041041041041041041041041041041041041041041041000477c62a208208208208208208208208208208208208208208208208208208208208208208208200094784104104104104104104104104104104104104104a4d0820820820820820820820820820820820820820820820979a1041041041041041041041041041041041041041041041041041041041041041000413c2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000e2784104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104100099b8820820820820820908ac20820a684104104109b420820820820865a1041041041041043ed08208208208208208225684104104104104104104104118b420820820820820820820820820823a68410410410410410410410410410410410410498c20820820820820820820820820820820820820820918ac61860a6104104104104104104104104104104104104104104104104104104104841041041041041041041301308208208244e001a5e00a59c05b4b8908aab08ac20820a68c543b23684561040ed0820829a3150ed18a87678d08ac2081da1041041ad18a8768c543b462a1da5f4208ac20820a68c543b462a1da3150ed09809a30c30531b68c5630c30534604640c00215e11584103b420820a68410410420d18a8768c543b462a1da1048c30c14c5ba10410410426d0820820820820871a30c5441048408c738006b3c22b0820768410414d0820820841a3150ed18a8768c543b4246181d88742082082106841041041042cd08208208208208208225684104104104104104104104104104104104124b462a208208242081d91700146784561040ed0820820841a1023420468408d0811a3150ed0820820d68410410420d0820820820820871a10410410410410410410411734208208208208208208208208208208240684104104104104104104104104104104104104104a4d08208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208002f9c4123158c30c14c2082082082082420820821068ec00a47e11584103b420820a68410410420d0811a1023420468408d0811a102342081da10410410426d0820820820820871a1041041041041041044ad0820820820820820820822b68410410410410410410410410411bb4208208208208208208208208208208208208208208258684104104104104104104104104104104104104104104104130b42082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000b87104104104123158c30c14c2082082082082082082082082090820820820820871b730035ff84561041041ad0811a1023420468408d0811a1023420468408d0811a102342081da10410410410b3420820820820821c68410410410410410444d0820820820820820820822b684104104104104104104104118b4208208208208208208208208208208f5a1041041041041041041041041041041041041041041041041041041383420820820820820820820820820820820820820820820820820820820827668410410410410410410410410410410410410410410410410410410410410410410410410410004bb882082082082082082082462b1861829841041041041041041041041041041041041041041041387003c6f10412315563158c08c43a3158408d08118d3422b0811887422b0811a1040ec75a1158408d0820829a10410532fe84561040ed0820820841a10410410426d0820820d6a8d08ac20468408d0820829a10410410410b3420820820820820822261048408df1a1158408d08207684104104109b42082082082082087d84104121048c303b13efed18ac61860a68c30c106b460820835a30410410426d0820820821368410410410410410444d0820820820820820822561041041041041210413013082086b8007cfc618ac61861835a30c30c30c30c30e30820820820820820820820820820820908208208208209809b01360261041047dc00305e3158c30c30c20c20820820820820820820820820820820820820820820820820820820824208208208208208208208208208208208208209809b0130820820827060020ee2082462aac62b1811887462b1861829a30232068c5630c0ec209181191b462b1860761041041210232c68c3151041041041210410532ee8c5630c305308208208208208208208240e8c30c54410410410410410410410410410410410410412db42082082082082082082082082082082082082093d8410484563150ed09809a30c0ec61a10410410410b34208208208209809b01308208234684104104104104104104104104130136026c04c20820825ce104121158408d0820829841041041210410412104104108325ebac0054fc019b78083bf02b65e0f2fbc4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece70 : Works 1400000000 6000000000 3 7 8 0 4 69428880102 :=
  checked 158 0x2115555845558456102310e8c55514cbfa115561158c543b13e84561040ed08209181189f462a1d9cb462aac62a1d8b77de845558456102310e84561040ed0824604621d18a8766cd0822b0824604621d08209181189f462a1da3158c08c43adf422b082076841048c08c4fa3150ed18a876c570c0ad809a30c305326e8c563023461860a68c08ca7800507c22b18a8768c5630234604634d18ac60468c08c2420464dd18ac20468408c69bf7001ecf84555841158408c4fa11584103b42091811887462a1d9b3422b0820768410412302316e8c543b462a1da47422b0820829a1041048c08c5ba3150ed8ac60461dd8ae0268c30c14c71a3158c08d1861829a302329e00147f08ac2081da1041041ad18a8768c543b62b1811877426026c04d8618219074208209809b0130822268c5630c0ec209181191b000c9784561040ed0820820d68408d0811a3150ed0918607621d082082602629d0820826026c302b1f684104104104c04c2088fa1041041041041041041041041041041203420820820820820820820820820820820820820820820825e68c5630c30530820820908208299ab001a6f84563150ed18ac60468c08c69a3158c08d1811848408c9ba3158c08d1860761048408cb3a3151041041048410414ca3a1158408d0820829a1040ecb380078b804def845558456102310e84561041041ad18a8764cd0822b0820820d68c543b462a1d9af422b0820768410414d082082460462dd18a876c5630230ee8c56302310eebd08ac20820a684104106b420468c543b4246181d8874260268c30c14c6da104c04d809b0c304323e8c3158c30c14c2460464cc00329e1158410414d0820820d68410410420d18a8768c543b42461860a627d0826026c302b1968410413013602610fb4208208208208208208208ada3158c30c14c20824204652c0044be11584103b420820a68410410420d0811a1023420468c543b420820835a10410410410432d08208208208208260264dd082082082082082082098098465d082082082082082082082082082082082091984123158c303b082082082090820820d676c00623e11584103b420820835a1041041083420468408d0811a1023420468410414d0820820841a10410410410b34208208208208208208228684104104104104104104115b42082082082082082082082082082082090da10410410410410410410410410410410410410410410410410410410410410410410410410410004d3882082082462b1860761041041041041041041048410410410410cb5c6004d6f08ac62a1da3158c08d18118d3462b1811a30c0ed1811937462b1811a30c3053082420465fd18ac6181d84104121040ecb1a30c54410410410412104104108337e8c5441041041041041041041048410410410410438d57a1158408d0820820d68410410410410cb4209181188757e00375e02317e1155611584103b420463ad08ac2081da1041041ad081197f422b0820768410414d0811a1023420467fd08ac2081da1041041ad0811a1023420468408d09181186f5f684561040ed0820829a1023420468408d0811a1023420820835a31512302313efcd08ac2081da1041041ad0811a1023420468408d0820829a10410410426d082082082082602641d18618a89809a302321600181f08ac20820a684104106b420468408d0811a102342081da1041041083420820820820821c684104104104104104104c04cbfa104104104104104104104104c04d8605686d18ac6181d841301361815a302335600295f08ac2081da1041053420468408d0811a1023420468408d08207684104106b420820820821668410410410410cb4208208208208208208208ada10410410410410410410410410410410486d08208208208208208208208208208208208208208208208209809b5f42082082082082082082082082082082082082082082082082082082082082082082082098098400137e24208246181d8b700265784561040ed0820829a1023420468408d0811a1023420468410414d0820820d684104104109b420820820820820820895a10410410410410410410456d08208208208208208208208208208e9a104104104104104104104104104104104104104104104104104cec2082090820820841800dfbc208ac20820a684104106b420468408d0811a1023420468408d0811a1041053420820821068410410410410cb420820820820821c684104104104104104112b4208208208208208208208208234684104104104104104104104104104104104104104104104bcd0820820820820820820820820820820820820820820820820991a10410410410410410410410410410410410410410410410410410410410410410004138820820820820820908208208208208208898016d7c618ac61860a68c30c30c20d1861861861859a30c30c30c30c32d1861861861861861889a30c30c30c30c30c30c30c10462d1861861861861861861861820820820901a30c30c30c30c30c30c30c30410410410486d1861861861861861861861820820820820820931a30c30c30c30c30c30c30c3041041041041041049ec20820820820820820820820820820820820820820820820820908208208208208208208208208208208208208208208208208209a9801687c62b1860768c30c306b461861861068c30c30c30c2cd18618618618619610410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410010e7c62aac62b1860761230232068c3151041230231ce8c5441041048c08c7fa3158c303b0820820820908208299c3462b1861829841041041041041048410410420d35a30c5441041041041041041041046ed18a8820820820820820820820820820820820820820820820991a10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410006538908ac20468410414d0820820841a10410410426d082082082082082082082602611af082462b8618218410412104105330600189e00d55c099b3c22aac22b0820768408c75a11584103b420820835a10232fe84561041053420468408d081199b4208ac20820835a1023420468408d0811a17422b0820820d68408d0811a1023420468408d082076abd08ac20468408d0820820d68410414cf1a1158408d0811a1040ed0820829a10410410426d0820820820821968408ddba1158408d0811a1041053420820835a10410410426d08208208208208208225684104104104104104104115b420820820820820820820820820823a68c543b000fbf84561023420468410414d0820820821368410410410410cb420820820820820820895a10410410410410410410410462d08208208208208208208208208208e984123150ec0044fe1158408d0820829a104104108342082082082082087da10410410410410411134208208208208208208208ada1041041041041041041041041041047ad082082082082082082082082082082082082496104121301346181d8c300169f84561023420468410414d0820820820859a10410410410410e3420820820820820820895a10410410410410410410410411a34208208208208208208208208208208f5a1041041041041041041041041041041041041041041041041323082082082420820821060033cf08ac20820a684104106b420820821068408d0811a1041053420820835a10410410410410410410410462d0820820820820820820820820823768410410410410410410410410410474d0820820820820820820820820820823d68410410410410410410410410410410480d0820820820820820820820820820820820919841041041041041041048410410410410410444c00921e11584103b420820835a104104108342082082084da10410410410410e342082082082082087da10410410410410410410411734208208208208208208208208c5a1041041041041041041041041041041041041041293082082082082082082082082082090820820820820820820822b60038af18ac61860a68c30c306b461861861861668c30c30c30c30cb461861861861861862268c30c30c30c30c30c312b082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082420820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800425c015cf8820918ac6046563158c30c14d1811903462b1860761048c08c8da3158c303b0820824604652d18ac61860a61041041230232f68c54410410410412302328e848c30c14c4fa10410410410410410410410411a34618a882082082082082082082082082090da3158c30c14c208208208208208208208208208208208208261e841041041041041041041041041041041048cd0820820820820820820820820820820820820820820820820820826d610410484561023420468410414d0820820841a10410410410432d0820820820820820822561041041048c5630c0ec208208208208242082082084da3b000e6f00761e047b5c4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece71 : Works 1400000000 6000000000 3 15 16 0 8 39819581835 :=
  checked 140 0x23155558c5558c543b16e8c5630232b18a89181189f462b1811a30231a698d18aab18ac6181d848c08c81a3158c30c14c2091811933462b1861860d61041048c08cbda3158408c4380052fc62aac62b1811887462b1860768c08c75a3158c30c14c20918607652d18a8820824604639d1862b1861860d61041041230233568c5441041041041048408cafa1158408d0820763ac00485e315563158c08c43a3158c30c14c24604646d18ac6181da30c30c1ac20918607671d18ac61860a61041048c08cb1a3158c30c306b08208208246181d9c3462b18607610410410410410484103b3e68c5630c0ed18618298410410410410410410484104106b5ce84561040ed0820820d68410414cd7800eb3c62aac62b1860768c08c75a3158c303b0918119034618ac61860a61048c08ca5a3151041041230231fe8c30c54410410412302328e8c5630c3053082082082082091861820d688d18ac61860a61041041041041041041230410410410b35968c3151041041041041041041041041210410410410b358e8c30c54410410410410410410410410410410498d08ac20468408d0820820d6841041041042cc242046a9c00a15e3155631512302313e8c54412302316e8c5630c30530820824604658d18ac61860a61041041048c08cc9a30c5630c30530820820820824604676d1862a2082082082082082461860a675d0820820820820820820918618618419ef462b1860761041041041041041041041048c30c30c30410438d95a30c5630c3053082082082082082082082082082082082097ba3158c30c14c208208208208208208208208208208208208208208208273e8c5630c305308208208208208208208208208208208208208208208208208208200082f8c31510410410410410410410410410410410410410410410410410410410410410410410410410410410400158f08ac20468410414d0820820821368410410410410410fb08209082076e5c011c3e315563158c303b091811903462b1861829841048c08ca5a3158c30c14c2082082460465ed18ac61860a61041041041230233568c3151041041041041230232ee8c5441041041041041048c08cc7a3158c303b461860a61041041041041041041230c30c30c26d8ba30c5441041041041041041041041230c30c30c30b355e8c5630c0ec20820820820820820820820820820820957a30c5630c305308208208208208208208208208208208208208208208273e8c315104104104104104104104104104104104104104104104104104104104104100042bc2082082082082082082082082082082082082082082082082082082082082082082082082080025de10410410410410410410410410410410410410410410410410410410410410410004138908ac20468408d0820820d684104104109b420820820820821c6104104121301346181d8c300093700a62f18aab18ac6181da30231d68c5630c0ec24604640d18ac6181d841041230232968c3158c30c14c20820824604664d18ac61860a61041041041230233568c5630c30530820820820820918119db462a20820820820820824604663d1862b1861829841041041041041041230234768c5630c305308208208208208208208208246046a0d082091861860d639d18a8820820820820820820820820820820820820949a1041041041041043ed0820820820820820889a10410410410410410410410462d0820820820820820820820820820820820919a104104104104104104104104104104104104104104aad0820820820820820820820820820820820820820820820820820820820820820820820800239c41041041230c5630c3053461860835a3041041ad082076841041041042cd0820820820820871a1041041041041041113082082082082082082426026c04d8098410447c003f3c02b0fc22b0820829a1041041083420820820820865a10410410410410e342082082082082087da1041041041041041113420820820820820820824604663d18a8768c543b462a1da3150ed18a8768c543b4246181d88742082082106841041041042cd0820820820820871a1041041041041041044ad08208208208208208208208208208e9a10410410410410410410410410410410410412634208208208208208208208208208208208208208252684104104104104104104104104104104104104104104104104c8d08208208208208208208208208208208208208208208208208208209c1a1041041041041041041041041041041041041041041041041041041041041041000413c2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080049de104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104002bae20820820820820820820918618ac61861861068c30c30c30c2cd1861861861861871a30c30c30c30c30c3ec20820820820820820820820820820820820820820824208208208208208208208208234600229e0201de11584103b420820a68410410420d0820820821368410410410410438d0820820820820821f68410410410410410444d08208208208208208208a1a1041041041041041041041173420468408d0811a102342081da1041041ad0820820820859a104104104104104104104104104104104104104104aad0820820820820820820820820820820820820820820825b684104104104104104104104104104104104104104104104bcd08208208208208208208208208208208208208208208208208267684104104104104104104104104104104104104104104104104104d4d08208208208208208208208208208208208208208208208208208209c1a10410410410410410410410410410410410410410410410410410410413b34208208208208208208208208208208208208208208208208208208208208209fda10410410410410410410410410410410410410410410410410410410410410410410400116f0820820820820820820820820820820820820820820820820820820820820820820820800239e10410410410410410410410410410410410410410410410410410410410410410410410400122f08208208208208208208208208208208208208208208208208208208208208208208208208200097784104104104104104104104104104104104104104104104104104104104104104104104104104104104104100057bc2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000b8784104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001c4f0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800431e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000983882082082082082082082082082082082082082082082461862a2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082090820820820820820820820820820820820820820820820820820820820820820820820820009170034be038a3c4104104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece72 : Works 1400000000 6000000000 2 1 2 4 16 46859481918 :=
  checked 163 0x8455584561040ed08118eb422b0820768408d0811937422b0820829a1023420468408ccda1158410414d0820820d68408d0811a1023420469ed08ac20820a684104106b420468408d0811a102342046b1d08ac20468408c69a104561041041ad0811a1023420468408d0811a1023420468408d082076ead08ac2081da1041041ad0811a1023420468408d0811a1023420468408d0820829a10410410410b342082083580057fc22b0820768410414d0811a1023420468408d0811a1023420468408d0820829a10410410426d0820820820859a1041041041041041044ad0811800737c208ac20820a68408d0811a1023420468408d0811a1023420468410414d0820820d68410410420d0820820820859a1041041041041041113420820820820820820820822e68410410410410410410410410410411eb42046002bff08ac2081da1041041ad0811a1023420468408d0811a10234204684103b420820a684104106b42082082084da10410410410432d08208208208208208208a1a1041041041041041041041041046ed0820820820820820820820820820820820919a104104104104104104104104104104104104104104104104104104dad0811800fffc208ac20820835a1023420468408d0811a1023420468408d0811a1023420820a68410410420d0820820820859a10410410410410e3420820820820820822268410410410410410410410410468d0820820820820820820820820820820820820820820820820991a10410410410410410410410410410410410410410410410410413534208208208208208208208208208208208208208208208208208208208208209fd848c543b002a2784561040ed0820829a1023420468408d0811a1023420468408d0811a1040ed0820820821368410410410410438d0820820820820821f68410410410410410410450d08208208208208208208208b9a10410410410410410410410410411d3420820820820820820820820820820820820820820820820985a10410410410410410410410410410410410410410410410410410410413b308208242460461bc009efe11584103b420820835a1023420468408d0811a1023420468408d0811a1041041ad0820820820820871a10410410410410411134208208208208208208228684104104104104104104104118b420820820820820820820820820820820820820820955a104104104104104104104104104104104104104104104b6d0820820820820820820820820820820820820820820820820991a10410410410410410410410410410410410410410410410410410410410410410410400116e2082082420918618298b700317f84561041041ad0820820841a1023420468408d0811a1023420820a684104104109b420820820820865a10410410410410411134208208208208208208208208208208240684104104104104104104104104104104104124b42082082082082082082082082082082082082093da10410410410410410410410410410410410410410412c34208208208208208208208208208208208208208208208208208209b5a10410410410410410410410410410410410410410410410410410410413b30820820820820908208208208598019bbc22b0820768410414d0820820d68410410420d0820820820859a10410410410432d0820820820820871a1041041041041043ed0820820820820820820822b68410410410410410410410410411bb420820820820820820820820820823a68410410410410410410410410410410410410410412ab4208208208208208208208208208208208208208208258684104104104104104104104104104104104104104104104104104d4d08208208208208208208208208208208208208208208208208208208208279610410410410410410410412104104104104104111300372784561040ed0820820d6841041041042cd0820820820820820889a10410410410410410410456d0820820820820820820820823168410410410410410410410410410474d0820820820820820820820820820820824368410410410410410410410410410410410410498d08208208208208208208208208208208208208208255684104104104104104104104104104104104104104104104104133b420820820820820820820820820820820820820820820820820820827061041041041041041041041041041041041210410410410410410410410411a300364f841158410410420d0820820820820871a1041041041041043ed0820820820820820822568410410410410410410450d08208208208208208208208b9a1041041041041041041041041046ed1820820820820820820820820820820824368c30c30410410410410410410410410410410410410412db461861820820820820820820820820820820820820820820985a30c30c30c104104104104104104104104104104104104104104104dac208208208208208208208208208208208208208208209082082082082082082082082082082082436006a4f1862b1861860d68c30c30c309b461861861861668c30c30c30c30c30fb461861861861861861862868c30c30c30c30c30c30c30c318b4618618618618618618618618618dda30c30c30c30c30c30c30c30c30c31d3461861861861861861861861861861861861925a30c30c30c30c30c30c30c30c30c30c30c30c30c9ec20820820820820820820820820820820820820820820820820820820820820820820820820820820908208208208208208208208208208208208208208208208208208208209d98018af882082082082082462aac618ac61861835a30232668c5630c3053461861835848c08cd7a3158c303b461860a68c30c306b082460468ad18ac61860a68c30c306b461861861061041230235168c3158c30c14d1861861841841041048c08d1fa3158c30c306b46186186184d841041041048c08d43a30c54410410410410412302331e8c30c3151041041041041041230233ae8c5630c0ed1861860d68c30c30c309b082082082082082082091811b7b462b1861860d68c30c30c20d1861861861361041041041041041041048c08deda3158c30c14d1861861841841041041041041041041041041230236be8c5630c30c1ad18618618418410410410410410410410410410412302374e8c3158c30c14d1861860d68c30c30c309b08208208208208208208208208208208208208209186186084180055bc61862b1861861861361041041041041041041041041041041041041041041041230c30c30c10432c00285e3158c30c14d1861861841841041041041041041041041041041041041041041041041048c30c30c30c10410fb000b3f8c30c5630c30c1ad1861861861361041041041041041041041041041041041041041041041041041048c30c30c30410410410450c00347e3158c30c14c2082082082082082082082082082082082082082082082082082082082091861861820820820820822b60017ef1862b1861860d61041041041041041041041041041041041041041041041041041041041041041041040014df1862b1861860d6104104104104104104104104104104104104104104104104104104104104104104104104104104104104104100066fc62b18607610410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410007a7c62a20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820011e7841151041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000d2bc208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208003f5c41041041041041041041041041211584103b420820a68410410420d0820820821368410410410410cb42082082082082087da10410410410410411134208208208208208208228684104104104104104104115b420820820820820820820820823468410410410410410410410410411bb420468408d08a87684543b422a1da3150ed18a8768c543b462a1da3150ed0918607621d0820820841a10410410410b342082082082082087da1041041041041041044ad08208208208208208208a1a10410410410410410410411734208208208208208208208208208208f5a1041041041041041041041041041041041041049ed08208208208208208208208208208208208208208255684104104104104104104104104104104104104104104104bcd0820820820820820820820820820820820820820820820820991a10410410410410410410410410410410410410410410410410410410410413e3420820820820820820820820820820820820820820820820820820820820820820820008878410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400224f0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820011b78410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400248f0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820012d78410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410009cbc20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800575c410410410410410410410410410410410410410410410410484561040ed0820820841a10410410426d0820820820859a1041041041041043ed08208208208208208208a1a1041041041041041041041173420820820820820820820820823468410410410410410410410410410474d0820820820820820820820820820820901a10410410410410410410410410410410410412634208208208208208208208208208208208208208252684104104104104104104104104104104104104104104104bcd08208208208208208208208208208208208208208208208261684104104104104104104104104104104104104104104104104104104e0d08208208208208208208208208208208208208208208208208208208209d9a1041041041041041041041041041041041041041041041041041041041041041040010af0820820820820820820820820820820820820820820820820820820820820820820820820009178410410410410410410410410410410410410410410410410410410410410410410410410410004bbc208208208208208208208208208208208208208208208208208208208208208208208208208208208208002a5e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040016af08208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208002f9e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000653c2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000dc78410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410007bbc208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208200106710410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410412104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104002aee03857c0dd7382a327 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece73 : Works 1400000000 6000000000 2 1 2 3 8 86679063753 :=
  combine 39819581835 46859481918 (by decide) (by decide) piece71 piece72 (by decide)

private theorem piece74 : Works 1400000000 6000000000 2 1 2 2 4 156107943855 :=
  combine 69428880102 86679063753 (by decide) (by decide) piece70 piece73 (by decide)

private theorem piece75 : Works 1400000000 6000000000 2 1 2 1 2 247096096055 :=
  combine 90988152200 156107943855 (by decide) (by decide) piece69 piece74 (by decide)

private theorem piece76 : Works 1400000000 6000000000 2 1 2 0 1 249445992614 :=
  combine 2349896559 247096096055 (by decide) (by decide) piece68 piece75 (by decide)

private theorem block14 (k : ℕ) (hl : 1400000000 ≤ k) (hu : 6000000000 ≠ 0 → k ≤ 6000000000) :
    rho k ≤ 24945/100000 :=
  from_tree 1400000000 6000000000 249445992614 k (by decide) hl hu piece76 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece77 : Works 6000000000 1000000000000 5 1 2 0 1 2738372 :=
  checked 13 0x108aaaaaaaab08aaaaaaac22aaaaac22aaaa35917422aaaaaab08aaaaab08aaaaaa4192f3e6fdd08aaaaaaac22aaaaac22aaaa35917422aaaaac22aaab08aab08aaa298cf2c684555555845555611554531ce84555561155453422aaaa3597b66e0015bf08aaaaab08aaaaab08aaaa8d645d08aaaaab08aab08aab08a8762dd08aab08a8762dd09a1155558455584543b16e845558455514c67a43000a578455555584555546b422aaab08aab08a8762dd08aaaac22aac22a1d8b7296afd08aaaac22b08a876561155453266845555558455556115561150ec5b94b3eef9c00407c00faf802f57 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece78 : Works 6000000000 1000000000000 5 4 6 0 3 546872883 :=
  checked 142 0x8455555556115555561155551ac8ba115555561155558455514c73a115555845558455514c6796363e84555555845555611554531ce84555561158408cac22a1d903422aac22a1da11584543b13e5fd9fa1155558455584543b16e84555841158408c4fa1150ecbfa1158408cac22b0820829848408c8da11584104106b082090820765ed08ac2081da10231d600126f08aab08ac2081da1048408c4394f422b0824204621d08a87653da1800b53c22aaab08aab08a8762dd08ac20465611584103b420463ad08aab08a8762dd49a115561158408c43a10456102342081d9034208ac20820a6841048408c4f997422aac2420461bd08a882420462dd08ac204621d3d800693c22aaab08aab08a8762dd08aab08ac204621d08ac2081d848408c81a1158408c43adf422aac22b08207627d08aaa29997000c2700457e0112fe115555561155558455514c73a1155558455584543b16e8455584543b16e8ad08aab08a87656115561158408c43a1151048408c5ba1150ed23a1155610456102313e845441048408c67a11510410410484103b25e84561040ed08118eb0008ff841155611584103b420463ad08aaa299fb00147784555561155453422aac22b0811887422a1d967422b0811958411512102316e84561040ec208209081194b422b08207627ddda1155611584103b090811903422a20824204633d08a88208208242081d92f422a2082082082082082090820820841a074208ac2082082084da10232c6001e2f08aab09081186f422a20908118b7420820908118b7422a2082082082420464bd08a88208208208209082082998f420820820821668410410410410410410410410468d082082082082082082082082082082082082082082082082082082082082796841158410410420c208242081d9ab001c57845558411584103b16e84561041053420820820820865a10233ee84561041041ad0820820821361041210410534ae84561040ed08209081189f420820a6848408c37a7b0010ef00964f08aab08ac2081da10231d684561040ed0820829a1150ecbfa11584103b420820a68410412102316e84543b422a1dac3422b0820768410412102316e841041048408c67a1150ed0820829a11512102313e00107f08ac20820a68410410420d08a87684543b42081da1041041ad08208208208219684104104104104104112b422b0820829841048408ca58006dfc22b08207684104106b420820821068408d0811a102342081da10410410834208208208216684104104104104104112b42082082082082082082082082082082082082093da10410410410410410410410410410410410410410410410410410410413b3090822a208208208242081d95f001c4784561041053420820821068408d0811a10234204684103b42082082084da10410410410410e34208208208208208208208ada1041041041041041041041041046ed0820820820820820820820820820820820820820820961841041211584104106b082082082082082420820821069ac00707e11584103b420468408d0811a1023420468408d0811a1023420468408d0811a1040ed0820820821368410410410410438d0820820820820821f68410410410410410410450d08208208208208208208208b9a10410410410410410410410410411d34208208208208208208208208208208208208208252684104104104104104104104104104104104104104104104104104104104ecc20820820820820820820820908ac2081d841041041041041041041041041041041041041041041041041041041210410410410410410410410410410410486c00339c01b23c22b0820829a1041041ad082082082136841041041042cd0820820820820871a1041041041041043ec20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820021a78455584543b422a1da1150ed08ac20820a68408c81a1158410414d0820820821361210233be8456104105342082082084da10410410410432c2090811aeb422b0820820d684104104109b082082082090820829ab7422b0820820d61041041041041041041041210410410410410e368684104561041041ac2082082082082082082082082082082082420820820820820820820820823460013ce20908ac2081da1041041ad08a87684543b420820835a10410410410410e34208208208208208208208208c5841211584104106b420820820820821c6104121041041048410414c8bb630012170073ce03c41e1155558455584543b422b08118872ce8455584561040ec4fa11584103b422a1d90348e845610232b08a87684543b422b08207684104104109b420466bd0822b0820829a1041041041041043ec2420820908118b75d684115841048408c4fa10410410426d08ac2081da10231d6bcc004b7e115561150ed08a87684561041053420820a64cd08ac2082082106841041041042cc24204689d08ac2081da1041041ad0820820820820871a1041041041041041041143082420820a600115f08ac20820835a10410410426d0820820820820871841041041041048410410410410cb0008d784561040ed08209081189f4242081d887420820820820821c68410410410410438d0822b0820829848408c9980058b80283f84555841158408c4fa1158410414c24204646d08ac2081da10410410830824204671d08ac20820a68410410420c2082090811a0f422b0820829a1041041083082082082082420820a6a7d0822b0820820d610410410410410412104104108353684561040ed0820820d610410410410410410410410410410410484104104104104104104115b00098f84544104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104100063b882090822b0820829a1023420468408d0811a1040ed0820820841a10410410410b34208208208208208222684104104104104104104104104104104121b42082082082082082082082082082082082082082082082082099d8410410484561041041ac20820820820820908208208242082082084d95f68e003ade0138fe1155558455584543b16e84555841158408c4fa1150ecbfa1158408cac208a8824204633d08a88208242081d8ff422b0820768408c75bd3422aac22b0811887422a20908118b7422b08207610410484103b2c6841151041041041210410532ee8410410410410410410410410411bb422b0820768410410420c2422a1d9c70011c784561023420820a68410412102316e84543b422a1da1040ed0820820821368410410410410438d0820820820820820820820820820820820919841041211584103b42082082106104104104104104121041041041210410410410432cd380042380182f845610232b08ac2081da10231d684561040ed0824204621ca7a104561041053420820820820821c6845441048408c67ad3422b0820829a10410410426d082082082082087184104104841041041041041041041210410410410432d27800577c22aac22b0820768408c75a104561041053090811933422a2082082082090820820820821967bd08aab0820820841a1158410410420d0824204621ccbabf000f8700504e01883c07b8382523f (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece79 : Works 6000000000 1000000000000 3 1 2 2 9 1786234612 :=
  checked 109 0x108aaaaab08aaaac22aac22a1d8b7422aaab08aaa298e74b68455556115561158408c43a1150ecb3a1155610456102313e84561210230de34d08aab08ac204621d08a87659dd3a115561155453422aac22b0811887422a1d967422aac22a1d8b767e0024cf08aaaac22aac22a1da1158408c43967422aac22b08207627d08ac2081da1150ec81a47422aac22a1da1150ed08ac2081da1041041083420824204627d09a1158410414d0820820820821968410410410410410410410410410410480d082082420462dc0025be1210232b08209081189f4208208242081d8e7422b081188761e002e7f08aab08a87684543b422b0820768410414c8da11584104106b42082082084da10410410410410410410410462d082082420462dc00213e11584104106b420820820820865a1041041041041041113082420820a6ead0822b0820820d68410410410410cb42082082082082082082286104104104104841041041042cc00271e11584103b420824204627d08208208242081d8ff42082082082090820829947420820820820821c68456104105309081191b000c9f005a5f08aaaac22aac22a1d8b7422aac22a20908118b7422a1d997422aac22b081188742090811887422a20820908118e7422a2082082082420820a657d0822b0820829a102323600163f09081195845448408c4fa1151041048408c73a1151041041041210410532be8410410420d08208208208208208208208231684561041041ad082082082082196121040ed1f8008afc22aac22a1da1158410414d0820829933422b0820829a1041041083090820820841a27422b08a876845448408c4fa10410484103b19e84561040ec4fb27000f6700681e020d9e1155558455514d08aaa29a1155611584103b13e84543b2fe845558411584103b16e8456104105342082082084da10410410410410e342046b4d08ac20468408d09081186f2d600170f08aab08ac2081d89f422b0820820841a102326684561040ed0820829a10410410426c2090811a5b420822b0820820820859a1041041041041043ec2082082420820835b77422b0820768408d0811a1041041ad08a89081189f526002d5f08aab08a87684561040ec4fa11584103b420820835a10232fe84561041041ad0820820821368410410410410438c242046c0d08208ac2082082084d841041210233b684561041053420820821068410410410410cb08208208208242082082106f0d08ac2081da1041053420820835a10410410426c20820820820820820820820824208208208208208222600151f08ac20820a610410410410410410410410410410410410410410410484104104104104104104104104104104104124b000bf784561040ed0820829a10234204684103b42082082082166841041041041041041041045cd0820820820820820820820820820820820820820820820979a11584103b08209081193300120f00865f08aab08208ac20462dd08ac2081da1041041ac24204665d08ac2081da10410410426c20908119df422b0820820d684104104109b082082420468fd08ac2081da1041041ad08208208213610410410410484104106b6968456104105342082082084d8410410410410410484104104109b68e841041158410410420c2082082082082082082082082082082082420820820820820820820822e60013cf0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800371c41211584103b420468408d0811a1023420820a6841041041042cd0820820820820821f684104104104104104104104104104104104104104104104bcc2082422a208208208242082083597700129f00929f08ac2081da1041041ad0820820841a10410410410b3420820820820865a10410410410410e3420468408d0811a1023420468408d0811a1023420468408d0811a102342081da104105342082082084da10410410410432d0820820820820820822568410410410410410410450d08208208208208208208208208d1a1041041041041041041041041041041203420820820820820820820820820820820820925a104104104104104104104104104104104104104104aad0820820820820820820820820820820820820820820820820991a1041041041041041041041041041041041041041041041041041353420820820820820820820820820820820820820820820820820820820820820820820820008e78410410410410410410410410410410410410410410410410410410410410410410410410410410004ebc2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080031de104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001cae20820820820820820820820820820820820820820070b78455584561150ec4fa104561041041ad08a87652d08ac2081da1041041ad08a8768408d08ac2081da10231d6bdd0822b0820829a1041041ad0811a1040ed0820829a1041041041041043ed08209081189f0008f78411584104106b420468408d08a8768410410420d08208208213684104104104104104104104118b0908a8820820908207645c0032fe11584103b420820835a1023420468408d0811a1023420820835a10410410410432d0820820820820820889a10410410410410410410410462d082082082082082082082082082082082082082082082082082082082736104104841151041041041041041210410410426d0f800d93c22b0811a1023420468408d0811a1023420468408d0820829a10410410410b3420820820820821c684104104104104104112b420820820820820820820820823468410410410410410410410410410411eb42082082082082082082082082082082082082082082082098584104104104104121151041041041041041041041041041041041041210410410410410410410456c0020bc012c78908aab08a87684543b422b0820768408c75a1158410410420d0820820820859848408d13a11584103b420820835a10410410410410e34208208208208208208958412104105300087f84561041041ad0820820841a10410410410410e30820820820820908208208208219600114f08ac20820a68410410420c20820820820820820820820820820820908208208208208208208208208208208208249600179e2422aac22a24204627d082082420462dd08a882082082420820a651d0820820820859a10410410410410410410456c2422b08207684104104109b4208208208208208208208ad8484561040ec20824242081d88732e0012fe0057dc01f6f80a44f039bef08aaaaab08aaaa8d68455556115561150ec5ba115545338e8455556115561150ec5ba115561158408c43a11584104106b4204646d08a876aad08aaaac22aac22a1d8b729600164f08aaaac22aac22a1d8b7422b0811958411584104106b09081194b422b08207627d6da1155610456102313e84561041053082420464cd08ac20820a6104104121040ecc9a10454410410410412104104108337e84561040ed0820820841a1150ecd78007f3c22aac22a24204627d08ac2081d841210232368454410410412102322e845441041041041041048410410420cf7a11584103b082082082082082082082090820820820820871b1342082082082082082082082082082082082082082082082082082082706841045610410410410432d08208208208208208208a1848410410484103b1cefcc0085de1158408cac22a1da10456104105319e841045610410410410b342082082082082087da1041048408c5bb4b422b082076841041041042cd08208208208208208208208208d18412104104104121041041aca38004e7c22aac22b0820768408c75a10412102313e8454410410484104106b28e84561041053420908118872ce0014be0081bc02e3fc22aaab08aab08ac204621d08a87659d08aab08ac204621d08a8820908118cf422a20820908118e7422a1db6f422aac22a24204627d08209081189f420820824204633d08a8820820820908207651d08208208213684561040ec24204640c0031de1155611512102313e8454412102316e845441041210231ce8410410410412102322e8454410410410410412104105334e8410410410410cb42082082082082082082082082082082406841158410410420c209081197b0015bf84561041041ad0820820841a1150ed08a8768484103b10e8410414d0820820821368410410410410410410450d08208208208208208208208208d18410484561040ed08208208418410410410484104106b50e00298f08ac20820835a10410410426d0811a1023420468408d08207684104106b420820820820865a10410410410410410411434208208208208208208208208208dda10410410410410410410410410410410412334208208208208208208208208208208208208208208208208208208208208209fd841041041210456104105308208208208208208208208242082082082082087db73002557121155611584103b13e841158410410420d081194b422b08207684104106b420820820821661048408d45a11584104106b420820820820865a1041041041041041113082082090820820d600102f08ac20820a684104104109b42082082082086584104104104104841041041042cc00211e11584103b4208208210610410410410410410410410410410410410410410410410412104104104104104104104104104104104104104104104104104104138300101f104845558454412102316e845441048408c67a11510410410484103b25e841041210410410426c97a1041041041041041041041041046ed0820820820820820820820820820820820820820820820820820820820820820800209c412104561041041083420820820820821c61041210454410410484104104121041041ac97a2300093f00414e013b3c05cf7c22aac22aa8a6561155558455584543b16e8455514ce3a1155558455584543b16e845558456102310e8412102310e84543b42e845610232b08a87640c0025be11555584561048408c43a1150eca7a1158408d0824204621d0820820908118cf422b08118875be84561040ed0820829a1150ed0820829a10410410426d08a882420462ddcfa11584103b420820a68410410420d08a8768410414d08208208208219684104104104104104104115b0908ac2081d84104121040ecb18006c3c22b08119584561041041ad081191b422b0820768410410420c20908119c7422b0820820d6104104121041041aceda11584104106b422a24204627ccb800797802f7f845558456102310e84561040ed0811a102326e84561041053420468408d0811a1048408c43a4b422b0820768410414d0811a102342081da1041041ad0820820820820821f6845441048408c678004c7c208ac20468408d0811a102342082082106841041041042cd08208208208208208208208208237612115104104121040ec8b800647c208ac20820821068410410410410438d0820820820820820822568410410410410410410410410410474c2082082422a20820820820820820908208208213687c0040de11584103b420820821068410410410410410fb4208208208208208222684104104104104104104115b4208208208208208208208208208208f5841041041041041041210410410410410410410411730013ff12115561151048408c5ba11584103b082090811933422a2082082082420820a657d08a882082082082082082090820820820859a4f422b08207610410410410410410410410410484104104104104104112b74684104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001ace20908ac20468410414d0820820820820871a10410410410410410410411730820908ac20820835841041048410410410484104106b28eadc00369c018c380792f84555555845558456102310e848408ca90e848408cac22a1d8eb58e8455584543b422b08207627d08ac20820835a10410410410b3420824204627d39a11584104106b420820820820821c68410410410410410410410410468c2420820820908208299170009ff845558456102310e845448408c4fa11510410484103b1fe841041041048410410420cafa11584104106b420908118872fe00188e007f7e115561150ed08a87684561040ed08118eb422b0820829a10410410830908119c7422b0820829a10410410426d082082082082087184121040ed8da11584103b420820821068410410410410438c2082082082090820820820859bf3422b0820829841041041041041041041041041048410410410410410410410410411bb0008c7121158410414d0811a1150ed0820829a10410410410b3420820820820820822261041211584104106b420820820820820822261041048454410410410484104106b2ee00102e00453c01953c22aaab08aab08a8762dd08aab08ac204621d08ac20820835848408c99a11584104106b082090820829993422b0820820d68411512102316e6bc002f9e1155611584103b420463ad08a8820908118cf422b082082984104121040ecbda1151041041041041041210410410410b343e84104104104104104112b0908208ac208208208216684104104104104104112b0820908ac2081d84104104121041041ace18004cf8019bf8455556115561150ec5ba115561158408c43a1151048408c5ba1151041048410414c8ba11584104106b420908118872fe00132f08ac2090811887420820908118b742082082090820763fd08208208213684104104104104104112b0908208a88208209082090820820d639cf980073fc22aac22b0811887422b082076845448408c4f967422b08207684104104109b4208208208208208208958484104104121041041ac97800427c22aac22b08207684543b20684561040ed08208208213610484104106b44e84555845448408c4fa11510410484104106b25e84561040ed08ac2081da1048408c4394f42e0012ce0046dc01047803d4f00cf3e030c7c0bed782a817 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece80 : Works 6000000000 1000000000000 3 1 2 1 3 2333107495 :=
  combine 546872883 1786234612 (by decide) (by decide) piece78 piece79 (by decide)

private theorem piece81 : Works 6000000000 1000000000000 3 1 2 0 1 2335845867 :=
  combine 2738372 2333107495 (by decide) (by decide) piece77 piece80 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece82 : Works 6000000000 1000000000000 7 3 4 0 2 348554638 :=
  checked 82 0x108aaaaab08aaaac22aaaa358ff422aaab08aab08aaa298cf422aaab08aaa298e74e684555561155558455514c73a11555584561048408c43a1150eca7a115561150ec5bac3422aaab08aab08a8762dd08aaa299c7000caf8455555584561150ecac22aa8a64cd08aab08ac204684543b1d684561210230de8410412102316e8456102310e98d08ac2046561150ec8180051fc22aac22b0811887422b0820768412102310e84543b36684561040ed08209081189f422a1da1041053420822b08118b764e84561040ed0820820d684543b420820820908118e7420820835a10410410410410e3422b0820761048408c8d80058bc22aac22b0820820d68408c8da11584103b0824204646d08ac2081d89f746003f7f08aaaac22aa8a6845558456102310e84543b2ce8455584561041041ad081191b422b0820761048408c8da11584103b13ee8d08aab08a87684561210230de34d08ac2420461bd08a8764dd8980097f8042cf8455556115561150ec5ba115561158408c43a1158408d08118d3422aa8a69ed08aab08ac2081da10410534204659d08ac2081da10234204684543b33684561041053420820835a1023420468410414d0824204621d87a115561158408c43a1048408c43a1150ed0b80091fc22aac22a1da11584103b420463ad08ac2081da1041053420820835a10233f684561040ed0820829a102342046848408c37a4b422b0820829a1023420468408d0820820d684104104109b422a20908118b77a684561040ed0820829a1023420468408d0820768410410420d0820820820820821f684104104104104104104115b0908a88208208242081d92f000e4f845558456102310e841151048408c67a11584103b082082090820765ed0822b0820762dc0023fc016b7c22aac22b0820768408c75a11584103b420468408c9ba1158408d0811a1023420465ad08ac2081da1023420468408d0811a1041053420824204627d89a104561041053420468408d0811a1040ed0820820d68410410410410438d082082420462dc0024be11584104106b42082082084da10410410410410e3420820820820820820822868410410410410410410410410410410410410410410412db090820820820908118ff00109f84561040ed0811a1023420468408d0811a102342081da1041041083420820820821668410410410410410fb4208208208208208208208208234684104104104104104104104104104104104104104a4d08208208208208208208208208208208208208208208208208209a984104121041041041041041041210410410833de003fcf08ac2081da1041041ad0820820820821968410410410410410fb420820820820820820895a10410410410410410410410410411d342082082082082082082082082082082090d841041041041048410410410410438c00561e115561158408c43a11584103b0824204646d08a8820824204639d08ac2081d841041041048410414ce1a1045441041041041041041041210410410410432d4ba1041041041041043ed08208ac20820820821668410410410410410444d08209081189f69600326e01ec5e115561158408c43a11584103b420463ad0822b0820829a10234204659d08ac204621d08ac2081da10410532368456104105342082082084da1041041ad07a104561041041083420820820820821c684104104104104104112b420820820820820820820820820823a684543b000b7f84561040ed0820820d68410410410410cb420820820820820820895a10410410410410410410410411a3420820820820820820820820820820820820824c6121040ec00427e11584103b420820835a1041041083420820820820865a1041041041041041041143420820820820820820820822e684104104104104104104104104104104104124b08208208242082082084d8009a3c22b0820820841a10410410410b3420820820820821c68410410410410410444d0820820820820820820822b68410410410410410410410410468c2082082082082082082082090820820820820820820822b600297f08ac2081da1041053420820835a10410410410b3420820820820821c684104104104104104112b420820820820820820820822e61041041041041041041041041041041041041041041041210410410410410410410410410410410410410410412c30018b7121155611512102313e841048408c4fa1151041041210231fe84544104104104121040ecafa104104104104104121041041acd3a10410410410410e3420820820820820820820820820820820824668410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410006fb890822b0820829a1041041041041043ec2082420820820908208299176f600536e026a3e1155558455514d08aab08ac204621d08a87659d08ac2046561045448408c5ba11584103b420820835841048408ce3a11584103b13e0010df08aab08ac2081d848408c81a1158410414c2090811933422b0820820d6104104121040ecd5a1158410414c2082082082082090820820841a534208ac20820821068410414cbd8008cfc22aac208ac204627d08ac2081d848408c81a1045441048408c73a10454410410412102325e84561041053082082082082420820a67cd08a882082082082082082082082420820820820865aaf422a208208208208208208208208208208208208208208208208209b5a104104104104104104104104104104104104104104104104104104104e6d0822b0820820841a10410410410410411130824208208242081d8e76f600527f08aab08ac204621d0822a2420462dd08a8820824204639d08a8820820824204645d08a8820820820824204651d0822a20820820820820908208299bf420820824208208208216657d08a8820820820820820820820820820820919a1041041041041041041041041041041041041049ec2082422b0820829a1041041ad0820820820859a1041041041041041041041173082082090820820820820824208208210669c00305c014bfc22aac22b0811887422b0820768408c75a11584103b420468408d09081186f39e845610234204684103b420820821068412102310ea4d08ac20820a68408d0811a1023420820a68410410410410cb420820820820820820820820820820820824661211510410412104105325e001b5f08ac20468408d0811a102342081da1041041ad08208208208219684104104104104104112b082082420820820820820908208208419a7000db7845558456102310e8411512102316e8456104105308209082082997b422b0820761041041041210410410833e68411584104106b4208a8908118b738e001e4e00e8dc057b382100f (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece83 : Works 6000000000 1000000000000 5 3 4 1 10 7290519786 :=
  checked 119 0x21155558455584543b16e84555841158408c4fa1150ecbfa1158408cac22a1da1150ed08a87672d08aab0822b081189f422a1da1150ed08ac2081da10231d6845610410534204640c00211e115561150ed08a87684561040ec4fa1158410414d08208299334208ac20820835a10410410426d0820820820820821f68408d8da11584103b420820a68408d08119b30010bf84555841158408c4fa1150ed08a8768411584103b16e841158410410420d081194b422b0820820d68410410410410cb420820820820820822268408da5a104561041053420820820821668410410410410410444d08208208208208208208208208d184121023000a5f841158410410420d0820820820859a1041041041041043ed08208208208208208208208208d184104121040ec002c7e1158410414d0820820d68408d08a8768410414d08a89081189f67e005a0f08aab08ac204621d08a87684543b422a1da1150ed08ac2081da1041041ad081197f4208ac20820a6841041041042cd0820820820820820889a102366684561041041ad0820820841a10410410410410e3420820820820820820820822e612102300090f84561040ed0820820d6841041041042cd082082082082196841041041041041041041045cc2082420460014cf08ac20820a684104104109b42082082082082087da10410410410410411134208208208208208208208ad841041041048410410420c00359e1045610410410426d0820820820821968410410410410410444d082082082082082082082082316104104104104104841041041042cc00363e11584104106b420820821068410410410410cb420820820820820822261041041041041041041041041041041041041048410410410410410410410410410474c0040be1158410414d0820820d68408d0811a102342082082106841041041042cd082082082082082082082082082082082436841151041210231ce001c2e01801e115561158408c43a1150ed08a87684543b422a1da11584103b13e84561041041ad0820820821368408cefa11584103b420820835a10410410410b3420820820820821c6841041041041041041041045cd0811800503c22b0820829a104104108342082082084da1041041041041041044ad0820820820820820820822b61048408c002bde11584103b420820835a10410410426d0820820820820821f684104104104104104104115b08208242081d800563c208ac20820821068410410410410cb42082082082082087da1041041041041041041143082082082090820820d60016ff08208ac2082082106841041041042cd0820820820821968410410410410410444d08208208208208208208a1841041041041041041048410410410410cb000f7784561040ed0820820d684104104109b42082082082082082082286104104104104104104104104104121041041041041041044ac0033fe1158410414d0820820d610410410410410410410410410410410410410410410410410410410410410410410410410410410410410412104104104104104104104104104104104104104104104104104104104104104104104100047380173f1211584103b420820835a1023420468408d0820829a104104108342082082082082082226841041041041041041041045cc20908ac20820a6104104121040ecc9800803807f7f8455584543b422a1da1150ed08a87684543b422a1da10456102313e84561040ed0820820841a10410410410b3420469cd08ac20820a68410410420d0820820821361048408d51a11584103b420820a684104106b42082082084da10410410410432c208242046fed08ac2081da104105342082082084da10410410410b3082082090811b7f420822b0820820841a10410410410b3420820820820865841041041048408deda11584104106b4208208208208658410410410410410484103b65e84561040ed0820829a10410410426c2082082082082082082420820835bab422b0820820d68410410420c2082082082082082082082082090820820820859800407c22b0820829a1041041ad082082082136841041041042cc208208208208208208208208208208208208242082082082082082082286001abf08ac2081da1041041ad0820820841841041041041041041041041041041041041041041041041041048410410410410410410410410411bb000e178411584104106b420820821061041041041041041041041041041041041041041041041041041041041041041210410410410410410410410410410410410492c00407e10456104105308208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208003bbc410410484561040ed0820829a1041041ad0820820841a1023420468408d0811a1040ed0820820d684104104109b42082082082082087da1041041041041041041143420820820820820820820820820823a684104104104104104104104104104104104104104104104104c8c20820820820908ac20820a684104106b082082082082082082090820820820859b5f0022cf01444f08aab08a87684561040ed08118eb4208a8824204633d0822a20824204639d08a8820820824204645d08ac2081d841041041048408cc9a1045441041041041048408cbba11510410410410410412102331e8411510410410410410410410412102340e8411510410410410410410410410412102346e8410410410410410410410410410484103b46e84561041053082082082082082082082082082082090820820d6d0d08a88208208208208208208208208208208208242082082106c9d0822b0820829841041041041041041041041041041041041041210410410426c00201e1151041041041041041041041041041041041041041041041041041383422b0820761041041041041041041041041041041041041041041041041041041041041000477c22a208208208208208208208208208208208208208208208208208208208208208208208200094784561040ec2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080031fe115104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001a6f08a88208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208200103784104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001c4f082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082001337104104104104104121158410414d0820820821368410410410410cb42082082082082087da1041041041041041044ad0820820820820820820820823168410410410410410410410410410474d0820820820820820820820820820820820820931a10410410410410410410410410410410410410410412c342082082082082082082082082082082082082082082082082099d84104104104104104104104104104104104104121158410414c208208208208208208208208208208208208208208208208208208209082082082082082082082082082082090180067380355f01b45e2422aac22b0820829a1150ec8da11584103b42090811887420820824204633d08a876aad08ac2081da10412102313e84543b422a1da1150ed49a104561041053420820824204633d08a87684543b42081da11512102313eeed08ac2081da1041053420820908118b7422a1da1150ed08a8768410414d0820820841a10410410410410e34208a8820908118e7000cd784561040ed0820829a1041041083420820820908118e7422a1da1150ed0908207621d0820820841a10410410410b3420820820820820820895a10410410410410410410410410410410410492d08a8820820908118ff00158f84561040ed0820820841a10410410410b3420468408d0811a1150ed0820820d68410410420d082082082082196841041041041041041041045cd0820820820820820820820820820820901a1041041041041041041041041041041041041041293420820820820820820820820820820820820820820820820820820820820820820820820820820009a710484561041053082082082082090820829a0b00276f84561040ed0820829a1041041083420468408d0811a1023420468408d08207684104104109b420820820820821c68410410410410410444d0820820820820820820822b68410410410410410410410410411bb4208208208208208208208208208208208208208208258684104104104104104104104104104104104104104104104130b42082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000b87104104104121158410414c2082082082082082082082082090820820820820871b730035cf84561041053420820821068408d0811a1023420468408d0811a1023420468408d0811a1040ed0820820820859a10410410410410e34208208208208208222684104104104104104104115b4208208208208208208208208c5a1041041041041041041041041041047ad08208208208208208208208208208208208208208255684104104104104104104104104104104104104104104104104104104104ecd082082082082082082082082082082082082082082082082082082082082082082082082082000977104104104104104104104845610410530820820820820820820820820820820820820820820908208208208208208208208208d180053b803faf10412115561158408c43a1150ed08a87684561040ec4fa11584103b420820a646d0822b0820820841a10410410426d0811a0f422b0820829a10410410410b342082082082082087da10410410410410410411434208208208208208208208208208208f5a1023000d0784561040ed0820820821368410410410410410fb420820820820820820820822e68410410410410410410410410411bb08242081d80069bc22b0820829a1041041083420820820820865a1041041041041041044ad0820820820820820820820823168410410410410410410410410411bb082082082090820820821360022bf0822b0820820d68410410410410438d08208208208208208225684104104104104104104115b0820820820820820820820820820908208208208208208208208b980082fc22b0820820841a10410410410410e308208208208208208208208208208208208208208208208208208208242082082082082082082082082082082082082082082082082099d8008e78820908aab08ac204621d08ac20820a68408c81a11584103b0824204646d08ac2081d841041048408cb1a10454410410410484103b2be84561041053082082082082082082090820820820859acb420820820820820820820820820820820820820825268410410410410410410410410410410410410498c2082422b0820768410414d0811a102342081da10410410426d0820820820820820820822b684104104104104104104104104104104104104127b0820908ac2081da10410410426c2082082422a20820820824208208359776f6002bbe00d29c049a3816d67 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece84 : Works 6000000000 1000000000000 5 3 4 0 2 7639074424 :=
  combine 348554638 7290519786 (by decide) (by decide) piece82 piece83 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece85 : Works 6000000000 1000000000000 3 3 4 1 6 83333333667 :=
  checked 1 0x0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece86 : Works 6000000000 1000000000000 3 3 4 0 2 90972408091 :=
  combine 7639074424 83333333667 (by decide) (by decide) piece84 piece85 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece87 : Works 6000000000 1000000000000 3 7 8 0 4 69419645972 :=
  checked 159 0x422aaab08aab08ac22a1d89f422aa8a665d08aab08ac22a1d89f422aac2420461bd08209081189f422a1da17422aac22a1d8b70008778455584561150ec4fa11584103b42090811887422a1d9b34208ac2090811887420824204627d08a87684543b52684561210230de841048408c4fa10410412102319e841041041210231ce84103b42420461bc0024fe1155611512102313e84543b2fe00314f08aab0822b08a8762dd08ac2081da1048408c43a1150ecd9a11584103b420820908118b7420820824204633d08a876b6d08ac20820a68410412102316e84543b422a1da1040ed08a89081189f71684561040ed0820820d684543b422a1da1150ed0820829a10410410410b3422b0820761048408c8d8004fbc22b08207684104106b42082082084da1023422a1da1040ed0820820d684104104109b42082082082082087da1041041041041041041041041041047ad0820820820820820820820820820820820820820820820979a1158410414c2082082420465ec0062de1155611584104106b4204646d08ac2081d8412102323684561041041ac20820824204664d08ac2081d89f000abf00861f08aab08ac204621d08ac20820835a1150ec99a104561041041ad0820820908118cf422a1da43422b0820768410414d082082420462dd08a87684543b422b08118876e684561041053420820835a10410410426d08a8768408d0820829a10410410834208a8824204633c0026fe1158410414d0820820d68410410420d08a87684543b42081da1041041ad0820820820859a10410410410410410410456d08a8820824204639c00393e11584103b420820a68410410420d0811a10234204684543b420820a6841041041042cd0820820820820820889a10410410410410410410411734208208208208208208208208208208208246610484561040ec2082082082420820a670c005dbe11584103b420820835a1041041083420468408d0811a1023420468410414d0820820841a10410410410b34208208208208208208228684104104104104104104115b42082082082082082082082082082082090da10410410410410410410410410410410410410410410410410410410413b3082082082422b082076104104104104104104104841041041042cd658011f3c22aac22b0820768408c75a1158410414d0820820d612102335e841151041048408c7fa104561041041083082082082090820829a23422b0820820d61041041041041041041048410410410410cb626841045610410410410b3420908118873ee00303e01ff1e1155611584103b420463ad08ac2081da1041041ad081197f422b0820768410414d0820820841a10234204697d08ac2081da1041041ad0820820841a1023420468408d09081186f6b684561040ed0820829a1041041083420468408d0811a1023420820835a11512102313e00114f08ac2081da1041041ad0820820841a1023420468408d0820768410410420d0820820820820871a10412102313e00169f08ac20820a684104106b420468408d0811a102342081da1041041083420820820820821c68410410410410410410450d082082082082082082082082082376845441041048408c7f80090fc22b0820768410414d0820820841a1023420468408d0811a102342081da104105342082082084da10410410410432d0820820820820820820822b684104104104104104104104104104104121b42082082082082082082082082082082082082082082082082099da10410410410410410410410410410410410410410410410410410410410410410410410004738908a882082082082090820765dc009c5e11584103b420820a68410410420d0811a1023420468408d0811a1041053420820835a10410410426d0820820820820820889a10410410410410410410456d08208208208208208208208208208e9a104104104104104104104104104104104104104104104104104cec20820908ac2081d8410410410410410484104106b476003fef08ac20820a684104106b420820821068408d0811a1023420468408d0811a1023420468410414d0820820841a10410410410432d0820820820820871a1041041041041041044ad08208208208208208208208208d1a10410410410410410410410410410410410492d0820820820820820820820820820820820820820820825b68410410410410410410410410410410410410410410410410410410410410410400104f0820820820820820820820820820820820820820820820820820820820820820820820820820009771041041041041048454410410410410410410410410410410412104104104104104111370e0078df08ac2081da104105342082082106841041041042cd0820820820821968410410410410410444d0820820820820820820820823168410410410410410410410410410410480d0820820820820820820820820820820824368410410410410410410410410410410410410498d0820820820820820820820820820820820820824f684104104104104104104104104104104104104104104104104133b0820820820820820820820820820820820820820820820820908208208208208208208208208208208208208208208208208209a9801a1fc22b08207684104106b42082082106841041041042cd0820820820821968410410410410410fb0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820023e78455584561040ed0820820d68408cbfa104561041041ac2090811963422b0820820d61041048408cbda11584103b4208208358410410412102341e84561041053082082082082082090820820841a6b4208a882082082082082082082420820820821669fd08a8820820820820820820820820820820820820820820820991a10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410006538908ac20468408d0811a1023420820835a10410410426d082082082082082082082082316104845441041048410414c978005ff803a0f02a86f08aab08ac2081da10231d684561040ed0820820d68408cbfa1158410414d0811a10234204666d0822b0820820d68408d0811a10234204685d08ac20820835a1023420468408d0811a102342081daaf422b0820829a1023420468408d0811a10234204684104106b420820a6e3d08ac20468410414d0820820d68408d0811a1023420468408d0811a104105342082082084da10410410410432d08118005dfc22b0820768410414d0811a1023420468408d0811a1023420820a684104106b42082082084da1041041041041041044ad0820820820820820820822b68410410410410410410410410410474d08a8760027bf08ac20820a68408d0811a1023420468408d0811a1023420820a684104104109b420820820820865a1041041041041041044ad0820820820820820820820823168410410410410410410410410410474d08208208208208208208208208208208208208208208209798484543b001b3784561041053420468408d0811a1023420468408d0811a1040ed0820820841a1041041041041043ed0820820820820820889a10410410410410410410456d0820820820820820820820820820823d684104104104104104104104104104104104124b420820820820820820820820820820820820820820820820820820820820827c61048484103b10e0044cf08ac2081da1041041ad0811a1023420468408d0811a1023420468408d0820829a10410410410b3420820820820821c684104104104104104112b420820820820820820820820823468410410410410410410410410410411eb420820820820820820820820820820820820820820955a104104104104104104104104104104104104104104104104104104104104104fec208208242082083580132fc22b0820768410414d0820820d68408d0811a1023420468408d0811a1023420468408d0811a1041053420820835a1041041041041043ed082082082082082082256841041041041041041041045cd0820820820820820820820820823768410410410410410410410410410410480d0820820820820820820820820820820820919a104104104104104104104104104104104104104104104104104104dac2082082082082082090820820820820820889801627c22b0820768408d0811a1023420468408d0811a1023420468408d0811a1023420468408d0811a1041053420820821068410410410410438d0820820820820821f6841041041041041041041045cd08208208208208208208208231684104104104104104104104104104104104104104a4d0820820820820820820820820820820820820820820820820991a1041041041041041041041041041041041041041041041041041353082082082082082082082082090820820820820820820822b600603f08ac20820a684104106b420820820821668410410410410cb4208208208208208222684104104104104104112b4208208208208208208208ada10410410410410410410410462c208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208209082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000f7700611e2082422b081195845448408c4fa11584103b0824204646d08ac2081d841041210232968456104105308208209081197b422a20820820820908119474208ac20820a610410410410410410484103b4a68410410410410410410410412104104108346e84115104104104104104104104104104841041041042cd6fa115104104104104104104104104104104104104104aad08a88208208208208208208208208208208208208208208208208208208208208208208208200097784104104104104104104104104104104104104104104104104104136b082082422b0820768410410420d0820820820859a1041041041041041044ad0820820820820820820820820820820820820824f61041041211584103b082082082082090820820841a230011c70090be05ec1c4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece88 : Works 6000000000 1000000000000 3 15 16 0 8 39825970677 :=
  checked 140 0x108aaaac22aac22a1d8b7422aa8a68455514d08aaa29a115561150ec5ba115561158408c43a11584104106b4204646d08a876aad08aab08ac2081da1041041ad081197f422b0820829a10410410830908119c7422b0820820d68410410420c20824204683d08a876001a1f08aab08ac204621d08ac2081da10231d684561041053420820835848408cd7a11584104106b420820821061048408cfba104561041041ac2082082420466ad08ac20820821061041041041048408cf9a11584103b13e002b1f08aab08ac204621d08ac20820a684104106b4204665d08ac2081da1041041ac20908119af422b0820829a10410410830820908119f7422b0820820d61041041048408cd5a11584103b42082082106104104104104121040ed43a11584103b420820a68410410420c2082082082082082090820820d6ded0822b0820820d68408c9980103fc22aac22a1da11584103b420463ad08ac2081da10410410834204665d0822b082082984121023296845610410410830820824204664d08208a8820820824204651d08ac20820a68410410420c2082082082090811a6f422b0820829a1041041083082082082082082082420820835b174208ac20820835841041041041041041041041210410410426d95a10411584104106b082082082082082082082082082090820820820820871bd3422b0820820d6841041041042cd0820820820820871a10236060061ff08aab08ac20820835a10232368454412102316e845610410530820824204658d08ac20820a684104106b082082090811a0f4208ac20820a684104106b082082082090811a574208ac208208358410410410410412102344684104104544104104104104104121040ed0fa11584103b08208208208208208208208242082082084dae34208ac20820a61041041041041041041041041041041048410410410410410fb0008078456104105342082083584104104104104104104104104104104104104104104100041bc22b0820829841041041041041041041041041041041041041041041041041041000417c208a882082082082082082082082082082082082082082082082082082082082082082082082082082082000ac78456104105342082082084da1041041041041043ed08208208208208208208208208d1a10410410410410410410410410411d30908118006cb8054f78455584561040ec24204640d08ac20820a610412102329684561041053420820835841041210233ee845610410534208208358410410412102344e8411584104106b082082082082420467cd08a88208208208208209081198f422b0820768410414c2082082082082082082420820a6b3d0822b0820820d61041041041041041041041210410410835f684561040ec2082082082082082082082082082082420820820820865b8b4208ac20820a6104104104104104104104104104104104104104104104e7d0822a20820820820820820820820820820820820820820820820820820820820820008578410410410410410410410410410410410410410410410410410410410410410410410410410004bbc22a2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080040dc484561041041ad0820820821368410410410410438d08208208208208208208208231610410484103b000a2f00c18f08aab08a87684561040ed08118eb422b08207612102320684561040ec208209081194b4208a882082082420464bd08a8820820820824204651d08a882082082082082420465dd08a88208208208208209081198f4208a8820820820820820820908119d7422a20820820820820820820820824204687d08ac2081d8410410410410410410410410410410484104106b65684544104104104104104104104104104104104104a4d08a8820820820820820820820820820820820820820820820991a115104104104104104104104104104104104104104104104104104dad0822a20820820820820820820820820820820820820820820820820820820820800209e11584103b08208208208208208208208208208208208208208208208208208208208208208208208208208002b3e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040016af0820820820820820820820820820820820820820820820820820820820820820820820800239c4104104121045610410410426d0820820820821968410410410410410444d0820820820820820820820823168410410410410410410410410411bb082082082082082420820820821660022ae01d29e1158410414d0820820841a1041041041210231fe8410410410412102322e841041041041048408c97a1041041041041048408ca3a10410410410410410412102331e8410410410410410410412102334e841041041041041041041041210233ae84543b422a1da1150ed08a8768484103b10e8410410420d0820820820859a10410410410410e3420820820820820820895a10410410410410410410410410411d3420820820820820820820820820820820820824c684104104104104104104104104104104104104104a4d0820820820820820820820820820820820820820820820820991a10410410410410410410410410410410410410410410410410410413834208208208208208208208208208208208208208208208208208208208208208200082784104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001a0f0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820015d710410410410410410410484104561041041083420820820821668410410410410438d0820820820820821f6841041041041041041041045cc20820820820820820820820820820820820820820908208208208208208208208208d1800a2b8085bf841158410414d0820820d684104104109b420820820820865a10410410410410e342082082082082087da1041041041041041041143420468408d0811a1023420468408d0811a1023420468408d0811a1023420468408d08207684104106b420820820821668410410410410438d0820820820820820889a10410410410410410411434208208208208208208208208c5a1041041041041041041041041046ed08208208208208208208208208208e9a1041041041041041041041041041041203420820820820820820820820820820820820820820955a10410410410410410410410410410410410410410410410410410413834208208208208208208208208208208208208208208208208208208208276684104104104104104104104104104104104104104104104104104104104104104100042bc20820820820820820820820820820820820820820820820820820820820820820820820800245e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041040015ef08208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208002e1e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000713c20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820010c78410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400260e20820820820820820820820820820820820820820820908208ac2082082084da10410410410432c208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208209082082082082082082082082082082082082082082082082082082082082082082082082000917003ade031dfc4104104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece89 : Works 6000000000 1000000000000 2 1 2 4 16 46850650351 :=
  checked 163 0x108aab08ac2081da10231d684561040ed0811a102326e84561041053420820821068408d08119fb422b0820829a1041041ad0811a1023420468408d3da1158410414d0820820d68408d0811a1023420468408d63a11584103b420820a684104106b420468408d0811a1023420468408dbba104561041041ad0820820841a1023420468408d0811a1023420468408d08207600102f08ac2081da1041041ad0820820841a1023420468408d0811a1023420468408d0820829a10410410410b34208208358005dfc22b0820768410414d0811a1023420468408d0811a1023420468408d0820829a10410410834208208208216684104104104104104112b42082082084d800797c208ac20820a68410410420d0811a1023420468408d0811a1023420468410414d0820820d68410410420d0820820820859a1041041041041041113420820820820820820820822e68410410410410410410410410410411eb42046002d7f08ac2081da1041041ad0811a1023420468408d0811a10234204684103b420820a684104106b420820821068410410410410cb420820820820820820822868410410410410410410410410411bb4208208208208208208208208208208208246684104104104104104104104104104104104104104104104104c8d08a876003edf0822b0820820d68410410420d0811a1023420468408d0811a1023420468408d0820829a1041041083420820820821668410410410410438d0820820820820820889a10410410410410410410410411a3420820820820820820820820820820820820925a10410410410410410410410410410410410410410412c34208208208208208208208208208208208208208208208208208208208208209fda10410410410410410410410410410410410410410410410410410410410410410410410410004a3c22a1d8018efc22b0820768410410420d0811a1023420468408d0811a1023420468408d0811a102342081da10410410426d0820820820820871a1041041041041043ed08208208208208208208a1a1041041041041041041041173420820820820820820820820820823a684104104104104104104104104104104104104104a4d08208208208208208208208208208208208208208208208208208208209d9a10410410410410410410410410410410410410410410410410410410410410410410410004738820908a8760062bf08ac2081da1041053420820835a1023420468408d0811a1023420468408d0811a1023420468408d0820820d68410410410410438d0820820820820820889a10410410410410410411434208208208208208208208208c5a10410410410410410410410410411d34208208208208208208208208208208208246684104104104104104104104104104104104104104104104104c8d0820820820820820820820820820820820820820820820820820820820820820820820008b710410412104105300307784561040ed0820820d68408d0811a1023420468408d0811a1023420468408d0811a1023420468410414d0820820821368410410410410cb420820820820820822268410410410410410410450d08208208208208208208208208208208243684104104104104104104104104104104104104127b4208208208208208208208208208208208208208208258684104104104104104104104104104104104104104104104104104136b42082082082082082082082082082082082082082082082082082082082766841041041041041041041041041041041041041041041041041041041041041041041040011ce2082082082090820820820859801f4bc22b0820829a1041041ad0811a1023420468408d0811a1023420468408d0811a1023420468408d0811a1023420468410414d0820820d6841041041042cd0820820820820871a1041041041041043ed0820820820820820820822b68410410410410410410410410411bb420820820820820820820820820823a68410410410410410410410410410410410410410412ab4208208208208208208208208208208208208208208258684104104104104104104104104104104104104104104104104104d4d082082082082082082082082082082082082082082082082082082082082796104104104104104104104121041041041041041113003e2784561041041ad0811a1023420468408d0811a1023420468408d0811a1023420468408d0811a1023420468408d0811a1040ed0820820d6841041041042cd0820820820820820889a10410410410410410410456d0820820820820820820820823168410410410410410410410410410474d0820820820820820820820820820820824368410410410410410410410410410410410410498d08208208208208208208208208208208208208208255684104104104104104104104104104104104104104104104104133b4208208208208208208208208208208208208208208208208208208270684104104104104104104104104104104104104104104104104104104104104104100042b882082082082082082082082082082082420820820820820820820820823460094cf08ac20820a684104106b420468408d0811a1023420468408d0811a1023420468408d0811a1023420468408d0811a1023420468408d0811a1040ed0820820841a10410410410410e342082082082082087da1041041041041041044ad08208208208208208208a1a10410410410410410410411734208208208208208208208208208dda10410410410410410410410410410410486d0820820820820820820820820820820820820820820825b684104104104104104104104104104104104104104104104130b4208208208208208208208208208208208208208208208208208209b5a104104104104104104104104104104104104104104104104104104104e6c208208208208208208208208208208208208208208242082082082082082082082082082082090d80253fc22b0811a102342081da1041041ad082082082136841041041042cd0820820820820821f68410410410410410410450d0820820820820820820820823168410410410410410410410410411bb420820820820820820820820820823a684104104104104104104104104104104104124b42082082082082082082082082082082082082093da104104104104104104104104104104104104104104104104c2d08208208208208208208208208208208208208208208208208209a9a104104104104104104104104104104104104104104104104104104dac208208208208208208208208208208208208208208208208208208208208208208208208208242082082082082082082082082082082082082082082082082082082082766008e3e20820820820820908aab08ac20468408c69a1150ed08a87684543b422a1da1150ed08a87684543b422a1da1150ed08a8768411584104106b420464cd08ac20820a684104106b42082082084da10234b684561040ed0820829a1041041ad0820820820859848408d77a1158410414d0820820d68410410420c208242046a2d0822b0820829a1041041083420820820821661041048408d81a11584104106b42082082084da10410410410432c2082082090811b634208ac20820820820865841041041041048408d35a1041045610410410410432c2082082082082090811ab3422b08207684104106b42082082084d841041041041041041048408dbda11584104106b4208208210684104104109b08208208208208208208242046f6d08ac20820a68410410420d0820820820859a10410410410432c20820820820820820820820908118004ffc22b0820820d68410410420d082082082082196104104104104104104104104104121023000907841158410414d0820820d684104104109b420820820821661041041041041041041041041041041041041048410410420c0030fe10411584104104109b420820820821661041041041041041041041041041041041041041041048410410410410cb000b9f84561041053420820821068410410410410cb08208208208208208208208208208208208208208208208242082082082082087d80067bc20822b0820820d684104104109b08208208208208208208208208208208208208208208208208208242082082082082082082286001a3f08ac20820a6841041041042cc20820820820820820820820820820820820820820820820820820820824208208208208208208208ad8006bfc208ac20820835a10410410426c208208208208208208208208208208208208208208208208208208208208208209082082082082082082082082082376001ebf0822b0820820d684104104109b4208208208216610410410410410410410410410410410410410410410410410410410410410410410410410410410410410007dfc22b0820768410410420c2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080041de11584104106b420820821061041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000a03c208a8820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800695e10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400212e20820820820820820820820820908ac2081da10410534208208210684104104109b420820820820865a1041041041041043ed0820820820820820889a10410410410410410411434208208208208208208208ada10410410410410410410410411a34208208208208208208208208208dda1041041041041041041041041041047ad082082082082082082082082082082090811a4f4208208208208208208208208208208208208242046abd08a87684543b422a1da1150ed08a87684543b422a1da1040ed0820820841a10410410410b342082082082082087da1041041041041041044ad08208208208208208208a1a10410410410410410410411734208208208208208208208208208208f5a1041041041041041041041041041041041041049ed08208208208208208208208208208208208208208255684104104104104104104104104104104104104104104104bcd0820820820820820820820820820820820820820820820820991a10410410410410410410410410410410410410410410410410410410410413e3420820820820820820820820820820820820820820820820820820820820820820820008878410410410410410410410410410410410410410410410410410410410410410410410410410410400140f08208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208002e1e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000683c20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820010078410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410009cbc20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800575c4104104104104104104104104104104104104104104104104841158410414d0820820841a10410410426d0820820820859a10410410410432d0811a1023420468408d0811a1023420468408d0811a1023420468408d0811a1023420468408d0811a1023420468408d0811a1023420468408d0811a1023420468408d0811a1023420468408d0811a1040ed0820820841a10410410426d0820820820859a1041041041041043ed08208208208208208208a1a1041041041041041041041173420820820820820820820820823468410410410410410410410410410474d0820820820820820820820820820820901a10410410410410410410410410410410410412634208208208208208208208208208208208208208252684104104104104104104104104104104104104104104104bcd08208208208208208208208208208208208208208208208261684104104104104104104104104104104104104104104104104104104e0d08208208208208208208208208208208208208208208208208208208209d9a1041041041041041041041041041041041041041041041041041041041041041040010af0820820820820820820820820820820820820820820820820820820820820820820820820009178410410410410410410410410410410410410410410410410410410410410410410410410410004bbc208208208208208208208208208208208208208208208208208208208208208208208208208208208208002a5e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040016af08208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208002f9e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000653c2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000dc78410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410007bbc208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208200106710410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410412104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104002eae03f9fc0e76f82e257 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece90 : Works 6000000000 1000000000000 2 1 2 3 8 86676621028 :=
  combine 39825970677 46850650351 (by decide) (by decide) piece88 piece89 (by decide)

private theorem piece91 : Works 6000000000 1000000000000 2 1 2 2 4 156096267000 :=
  combine 69419645972 86676621028 (by decide) (by decide) piece87 piece90 (by decide)

private theorem piece92 : Works 6000000000 1000000000000 2 1 2 1 2 247068675091 :=
  combine 90972408091 156096267000 (by decide) (by decide) piece86 piece91 (by decide)

private theorem piece93 : Works 6000000000 1000000000000 2 1 2 0 1 249404520958 :=
  combine 2335845867 247068675091 (by decide) (by decide) piece81 piece92 (by decide)

private theorem block15 (k : ℕ) (hl : 6000000000 ≤ k) (hu : 1000000000000 ≠ 0 → k ≤ 1000000000000) :
    rho k ≤ 24945/100000 :=
  from_tree 6000000000 1000000000000 249404520958 k (by decide) hl hu piece93 (by decide)

private theorem by_intervals (n : ℕ) (lo : 10000000 ≤ n) (hi : n ≤ 1000000000000) :
    rho n ≤ 24945/100000 := by
  by_cases e8 : n ≤ 13500000
  · exact block8 n (by omega) (fun _ => e8)
  by_cases e9 : n ≤ 26000000
  · exact block9 n (by omega) (fun _ => e9)
  by_cases e10 : n ≤ 52000000
  · exact block10 n (by omega) (fun _ => e10)
  by_cases e11 : n ≤ 130000000
  · exact block11 n (by omega) (fun _ => e11)
  by_cases e12 : n ≤ 400000000
  · exact block12 n (by omega) (fun _ => e12)
  by_cases e13 : n ≤ 1400000000
  · exact block13 n (by omega) (fun _ => e13)
  by_cases e14 : n ≤ 6000000000
  · exact block14 n (by omega) (fun _ => e14)
  exact block15 n (by omega) (fun _ => hi)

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

theorem strict_H3 (n : ℕ) (lo : 10000000 < n) (hi : n ≤ 1000000000000) :
    rho n < rho 7254 := by
  rw [pc_ratio]
  exact lt_of_le_of_lt (by_intervals n lo.le hi) (by norm_num)

end OMA.A342100

theorem OMA.solution : OMA.R_oeis_a342100_R2.H3 := by
  intro n lo hi
  exact (OMA.A342100.strict_H3 n lo hi).le
