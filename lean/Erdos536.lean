module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Cast.Order.Field

@[expose] public section

namespace Erdos536

def IsLcmTriangle (a b c : ℕ) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ Nat.lcm a b = Nat.lcm b c ∧ Nat.lcm b c = Nat.lcm a c

def LcmTriangleFree (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ IsLcmTriangle a b c

theorem isLcmTriangle_mul_left {a b c d : ℕ} (hd : 0 < d) :
    IsLcmTriangle (d * a) (d * b) (d * c) ↔ IsLcmTriangle a b c := by
  simp only [IsLcmTriangle, Nat.lcm_mul_left, ne_eq, Nat.mul_right_inj hd.ne']

theorem LcmTriangleFree.image_mul_left {A : Finset ℕ} (hA : LcmTriangleFree A)
    {d : ℕ} (hd : 0 < d) : LcmTriangleFree (A.image fun a => d * a) := by
  intro a ha b hb c hc habc
  obtain ⟨a₀, ha₀, ea⟩ := Finset.mem_image.mp ha
  obtain ⟨b₀, hb₀, eb⟩ := Finset.mem_image.mp hb
  obtain ⟨c₀, hc₀, ec⟩ := Finset.mem_image.mp hc
  subst a b c
  exact hA a₀ ha₀ b₀ hb₀ c₀ hc₀ ((isLcmTriangle_mul_left hd).mp habc)

theorem isLcmTriangle_pair_products {d x y z : ℕ} (hd : 0 < d)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hyz : y.Coprime z) (hxz : x.Coprime z) :
    IsLcmTriangle (d * (y * z)) (d * (x * z)) (d * (x * y)) := by
  have ne_of_coprime {a b : ℕ} (ha : 1 < a) (hab : a.Coprime b) : a ≠ b := by
    rintro rfl
    exact (ne_of_gt ha) ((Nat.coprime_self a).mp hab)
  have hxy' := ne_of_coprime hx hxy
  have hyz' := ne_of_coprime hy hyz
  have hxz' := ne_of_coprime hx hxz
  apply (isLcmTriangle_mul_left hd).mpr
  have h₁ : Nat.lcm (y * z) (x * z) = x * (y * z) := by
    rw [Nat.lcm_mul_right, hxy.symm.lcm_eq_mul]
    ac_rfl
  have h₂ : Nat.lcm (x * z) (x * y) = x * (y * z) := by
    rw [Nat.lcm_mul_left, hyz.symm.lcm_eq_mul]
    ac_rfl
  have h₃ : Nat.lcm (y * z) (x * y) = x * (y * z) := by
    rw [Nat.mul_comm x y, Nat.lcm_mul_left, hxz.symm.lcm_eq_mul]
    ac_rfl
  refine ⟨?_, ?_, ?_, h₁.trans h₂.symm, h₂.trans h₃.symm⟩
  · exact fun h => hxy'.symm ((Nat.mul_left_inj (by omega : z ≠ 0)).mp h)
  · exact fun h => hyz'.symm ((Nat.mul_right_inj (by omega : x ≠ 0)).mp h)
  · rw [Nat.mul_comm x y]
    exact fun h => hxz'.symm ((Nat.mul_right_inj (by omega : y ≠ 0)).mp h)

open scoped BigOperators

private theorem prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : ∀ i j, i ≠ j → (f i).Coprime (f j)) {n : ℕ}
    (hdvd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hcop' : (f i).Coprime (∏ j ∈ s, f j) :=
      Nat.Coprime.prod_right fun j hj => hcop i j (fun hij => hi (hij.symm ▸ hj))
    exact hcop'.mul_dvd_of_dvd_of_dvd (hdvd i (Finset.mem_insert_self i s))
      (ih fun j hj => hdvd j (Finset.mem_insert_of_mem hj))

theorem lcm_prod_of_dvd {ι : Type*} [Fintype ι] {a b n : ι → ℕ}
    (hcop : ∀ i j, i ≠ j → (n i).Coprime (n j))
    (ha : ∀ i, a i ∣ n i) (hb : ∀ i, b i ∣ n i) :
    Nat.lcm (∏ i, a i) (∏ i, b i) = ∏ i, Nat.lcm (a i) (b i) := by
  classical
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd
      (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Nat.dvd_lcm_left (a i) (b i))
      (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Nat.dvd_lcm_right (a i) (b i))
  · apply prod_dvd_of_pairwise_coprime
    · exact fun i j hij =>
        (hcop i j hij).of_dvd (Nat.lcm_dvd (ha i) (hb i)) (Nat.lcm_dvd (ha j) (hb j))
    · intro i hi
      apply Nat.lcm_dvd
      · exact (Finset.dvd_prod_of_mem _ hi).trans (Nat.dvd_lcm_left _ _)
      · exact (Finset.dvd_prod_of_mem _ hi).trans (Nat.dvd_lcm_right _ _)

theorem eq_of_prod_eq_of_coprime {ι : Type*} [Fintype ι] {a b : ι → ℕ}
    (hcop : ∀ i j, i ≠ j → (a i).Coprime (b j))
    (hab : (∏ i, a i) = ∏ i, b i) : a = b := by
  classical
  have dvd_of_dvd_prod (u v : ι → ℕ)
      (h : ∀ i j, i ≠ j → (u i).Coprime (v j))
      (huv : (∏ i, u i) ∣ ∏ i, v i) (i : ι) : u i ∣ v i := by
    have hcop' : (u i).Coprime (∏ j ∈ Finset.univ.erase i, v j) :=
      Nat.Coprime.prod_right fun j hj => h i j (Finset.ne_of_mem_erase hj).symm
    apply hcop'.dvd_mul_right.mp
    rw [Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans huv
  funext i
  exact Nat.dvd_antisymm (dvd_of_dvd_prod a b hcop (dvd_of_eq hab) i)
    (dvd_of_dvd_prod b a (fun i j hij => (hcop j i hij.symm).symm) (dvd_of_eq hab.symm) i)

theorem injective_prod_of_coprime {ι : Type*} [Fintype ι] {S : ι → Finset ℕ}
    (hcop : ∀ i j, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, u.Coprime v) :
    Function.Injective (fun t : ∀ i, S i => ∏ i, (t i : ℕ)) := by
  intro a b hab
  have h := eq_of_prod_eq_of_coprime
    (a := fun i => (a i : ℕ)) (b := fun i => (b i : ℕ))
    (fun i j hij => hcop i j hij _ (a i).property _ (b j).property) hab
  funext i
  exact Subtype.ext (congrFun h i)

theorem isLcmTriangle_prod {ι : Type*} [Fintype ι] {a b c n : ι → ℕ}
    (hcop : ∀ i j, i ≠ j → (n i).Coprime (n j))
    (ha : ∀ i, a i ∣ n i) (hb : ∀ i, b i ∣ n i) (hc : ∀ i, c i ∣ n i)
    (hlocal : ∀ i, (a i = b i ∧ b i = c i) ∨ IsLcmTriangle (a i) (b i) (c i))
    (hactive : ∃ i, IsLcmTriangle (a i) (b i) (c i)) :
    IsLcmTriangle (∏ i, a i) (∏ i, b i) (∏ i, c i) := by
  obtain ⟨i, hi⟩ := hactive
  refine ⟨fun h => hi.1 (congrFun (eq_of_prod_eq_of_coprime (fun j k hjk => (hcop j k hjk).of_dvd (ha j) (hb k)) h) i),
    fun h => hi.2.1 (congrFun (eq_of_prod_eq_of_coprime (fun j k hjk => (hcop j k hjk).of_dvd (hb j) (hc k)) h) i),
    fun h => hi.2.2.1 (congrFun (eq_of_prod_eq_of_coprime (fun j k hjk => (hcop j k hjk).of_dvd (ha j) (hc k)) h) i), ?_, ?_⟩
  · rw [lcm_prod_of_dvd hcop ha hb, lcm_prod_of_dvd hcop hb hc]
    apply Finset.prod_congr rfl
    intro j _
    rcases hlocal j with ⟨h₁, h₂⟩ | h
    · rw [h₁, h₂]
    · exact h.2.2.2.1
  · rw [lcm_prod_of_dvd hcop hb hc, lcm_prod_of_dvd hcop ha hc]
    apply Finset.prod_congr rfl
    intro j _
    rcases hlocal j with ⟨h₁, h₂⟩ | h
    · rw [h₁]
    · exact h.2.2.2.2

private theorem isLcmTriangle_of_labels {q : Fin 3 → ℕ} (h : IsLcmTriangle (q 0) (q 1) (q 2))
    {x y z : Fin 3} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    IsLcmTriangle (q x) (q y) (q z) := by
  have swap {a b c : ℕ} (h : IsLcmTriangle a b c) : IsLcmTriangle b a c := by
    obtain ⟨hab, hbc, hac, h₁, h₂⟩ := h
    refine ⟨hab.symm, hac, hbc, ?_, h₂.symm⟩
    rw [Nat.lcm_comm b a]
    exact h₁.trans h₂
  have rotate {a b c : ℕ} (h : IsLcmTriangle a b c) : IsLcmTriangle b c a := by
    obtain ⟨hab, hbc, hac, h₁, h₂⟩ := h
    refine ⟨hbc, hac.symm, hab.symm, ?_, ?_⟩
    · rw [Nat.lcm_comm c a]
      exact h₂
    · rw [Nat.lcm_comm c a, Nat.lcm_comm b a]
      exact (h₁.trans h₂).symm
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    first
    | contradiction
    | exact h
    | exact swap h
    | exact rotate h
    | exact rotate (rotate h)
    | exact swap (rotate h)
    | exact swap (rotate (rotate h))

theorem isLcmTriangle_band_products {ι : Type*} [Fintype ι] (q : ι → Fin 3 → ℕ)
    (hcop : ∀ i j, i ≠ j → ∀ r s, (q i r).Coprime (q j s))
    (hband : ∀ i, (q i 0 = q i 1 ∧ q i 1 = q i 2) ∨ IsLcmTriangle (q i 0) (q i 1) (q i 2))
    (x y z : ι → Fin 3)
    (hpattern : ∀ i, (x i = y i ∧ y i = z i) ∨ (x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i))
    (hactive : ∃ i, x i ≠ y i ∧ IsLcmTriangle (q i 0) (q i 1) (q i 2)) :
    IsLcmTriangle (∏ i, q i (x i)) (∏ i, q i (y i)) (∏ i, q i (z i)) := by
  have hdvd (i : ι) (r : Fin 3) : q i r ∣ ∏ s, q i s :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  have hc : ∀ i j, i ≠ j → (∏ r, q i r).Coprime (∏ s, q j s) :=
    fun i j hij => Nat.Coprime.prod_left fun r _ =>
      Nat.Coprime.prod_right fun s _ => hcop i j hij r s
  apply isLcmTriangle_prod hc (fun i => hdvd i (x i)) (fun i => hdvd i (y i))
    (fun i => hdvd i (z i))
  · intro i
    rcases hpattern i with ⟨hxy, hyz⟩ | ⟨hxy, hyz, hxz⟩
    · exact Or.inl ⟨congrArg (q i) hxy, congrArg (q i) hyz⟩
    · rcases hband i with h | h
      · have hall (r : Fin 3) : q i r = q i 0 := by
          fin_cases r
          · rfl
          · exact h.1.symm
          · exact (h.1.trans h.2).symm
        exact Or.inl ⟨(hall _).trans (hall _).symm, (hall _).trans (hall _).symm⟩
      · exact Or.inr (isLcmTriangle_of_labels h hxy hyz hxz)
  · obtain ⟨i, hxy, h⟩ := hactive
    rcases hpattern i with ⟨heq, _⟩ | ⟨_, hyz, hxz⟩
    · exact (hxy heq).elim
    · exact ⟨i, isLcmTriangle_of_labels h hxy hyz hxz⟩
end Erdos536

#print axioms Erdos536.isLcmTriangle_mul_left
#print axioms Erdos536.LcmTriangleFree.image_mul_left
#print axioms Erdos536.isLcmTriangle_pair_products
#print axioms Erdos536.lcm_prod_of_dvd
#print axioms Erdos536.injective_prod_of_coprime
#print axioms Erdos536.isLcmTriangle_band_products

open scoped BigOperators

namespace Erdos536

section MarginalCompletion

variable {α : Type*} [Fintype α]

/-- The pushforward of the triple weights along coordinate evaluation. -/
noncomputable def tripleMarginal (w : (Fin 3 → α) → ℝ) (i : Fin 3) (x : α) : ℝ := by
  classical
  exact ∑ t, if t i = x then w t else 0

def SymmetricTripleWeights (w : (Fin 3 → α) → ℝ) : Prop :=
  ∀ (e : Equiv.Perm (Fin 3)) (t : Fin 3 → α), w (t ∘ e) = w t

/-- Keep only triples whose three coordinate densities pass the cutoff. -/
noncomputable def truncateTripleWeights (w : (Fin 3 → α) → ℝ) (g : α → ℝ)
    (K : ℝ) (t : Fin 3 → α) : ℝ := by
  classical
  exact if ∀ i, g (t i) ≤ 6 * K then w t / (12 * K) else 0

/-- The pushforward of the residual weights along the constant-triple map. -/
noncomputable def constantTripleWeights (r : α → ℝ) (t : Fin 3 → α) : ℝ := by
  classical
  exact if t = Function.const (Fin 3) (t 0) then r (t 0) else 0

/-- Complete the truncated law with the difference of the target and truncated marginals. -/
noncomputable def completeTripleWeights (w : (Fin 3 → α) → ℝ) (g γ : α → ℝ)
    (K : ℝ) (t : Fin 3 → α) : ℝ :=
  truncateTripleWeights w g K t +
    constantTripleWeights (fun x => γ x - tripleMarginal (truncateTripleWeights w g K) 0 x) t

theorem sum_tripleMarginal (w : (Fin 3 → α) → ℝ) (i : Fin 3) :
    ∑ x, tripleMarginal w i x = ∑ t, w t := by
  classical
  unfold tripleMarginal
  rw [Finset.sum_comm]
  simp

theorem tripleMarginal_eq_of_symmetric {w : (Fin 3 → α) → ℝ}
    (hw : SymmetricTripleWeights w) (i j : Fin 3) (x : α) :
    tripleMarginal w i x = tripleMarginal w j x := by
  classical
  let e := Equiv.swap i j
  let p : (Fin 3 → α) ≃ (Fin 3 → α) := Equiv.piCongrLeft' (fun _ => α) e
  unfold tripleMarginal
  apply Fintype.sum_equiv p
  intro t
  change (if t i = x then w t else 0) = (if t (e.symm j) = x then w (t ∘ e.symm) else 0)
  rw [hw e.symm t]
  simp [e]

omit [Fintype α] in
theorem symmetric_truncateTripleWeights {w : (Fin 3 → α) → ℝ}
    (hw : SymmetricTripleWeights w) (g : α → ℝ) (K : ℝ) :
    SymmetricTripleWeights (truncateTripleWeights w g K) := by
  classical
  intro e t
  unfold truncateTripleWeights
  have hcut : (∀ i, g (t (e i)) ≤ 6 * K) ↔ ∀ i, g (t i) ≤ 6 * K :=
    ⟨fun h i => by simpa using h (e.symm i), fun h i => h (e i)⟩
  simp only [Function.comp_apply, hcut, hw e t]

private theorem tripleMarginal_constantTripleWeights (r : α → ℝ) (i : Fin 3) (x : α) :
    tripleMarginal (constantTripleWeights r) i x = r x := by
  classical
  unfold tripleMarginal
  rw [Fintype.sum_eq_single (Function.const (Fin 3) x)]
  · simp [constantTripleWeights]
  · intro t h
    unfold constantTripleWeights
    split_ifs with hi ht
    · exfalso
      apply h
      have hx : t 0 = x := (congrFun ht i).symm.trans hi
      rw [← hx]
      exact ht
    · rfl
    · rfl

/-- A union bound and the second moment bound leave at least half the original mass. -/
theorem sum_truncateTripleWeights_ge {w : (Fin 3 → α) → ℝ} {μ g : α → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hw : ∀ t, 0 ≤ w t) (hw_sum : ∑ t, w t = 1)
    (hμ : ∀ x, 0 ≤ μ x) (hmarg : ∀ i x, tripleMarginal w i x = g x * μ x)
    (hmoment : ∑ x, g x ^ 2 * μ x ≤ K) :
    1 / (24 * K) ≤ ∑ t, truncateTripleWeights w g K t := by
  classical
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let bad (i : Fin 3) (t : Fin 3 → α) := if 6 * K < g (t i) then w t else 0
  have hbad_nonneg (i) (t) : 0 ≤ bad i t := by
    unfold bad
    split_ifs <;> simp [hw]
  have hbad (i : Fin 3) : ∑ t, bad i t ≤ 1 / 6 := by
    have hsplit (t : Fin 3 → α) :
        bad i t = ∑ x, if 6 * K < g x then (if t i = x then w t else 0) else 0 := by
      unfold bad
      rw [Fintype.sum_eq_single (t i)]
      · simp
      · intro x hx
        split_ifs <;> simp_all [eq_comm]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    calc
      _ = ∑ x, if 6 * K < g x then g x * μ x else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        split_ifs with hx
        · exact hmarg i x
        · simp
      _ ≤ ∑ x, (g x ^ 2 * μ x) / (6 * K) := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs with hx
        · apply (le_div_iff₀ (by positivity)).2
          have hp : (6 * K) * g x ≤ g x * g x :=
            mul_le_mul_of_nonneg_right hx.le (by linarith)
          simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using
            mul_le_mul_of_nonneg_right hp (hμ x)
        · exact div_nonneg (mul_nonneg (sq_nonneg _) (hμ x)) (by positivity)
      _ ≤ 1 / 6 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
  have hpoint (t : Fin 3 → α) :
      w t ≤ (12 * K) * truncateTripleWeights w g K t + ∑ i, bad i t := by
    unfold truncateTripleWeights
    split_ifs with ht
    · have hsum : 0 ≤ ∑ i, bad i t := Finset.sum_nonneg fun i _ => hbad_nonneg i t
      have he : 12 * K * (w t / (12 * K)) = w t :=
        mul_div_cancel₀ _ (by positivity)
      linarith
    · push Not at ht
      obtain ⟨i, hi⟩ := ht
      have hsingle : bad i t ≤ ∑ j, bad j t :=
        Finset.single_le_sum (fun j _ => hbad_nonneg j t) (Finset.mem_univ i)
      simpa [bad, hi] using hsingle
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpoint t
  rw [hw_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (f := fun t i => bad i t)] at hsum
  have htotal : ∑ i, ∑ t, bad i t ≤ (1 : ℝ) / 2 := by
    calc
      _ ≤ ∑ _i : Fin 3, (1 : ℝ) / 6 := Finset.sum_le_sum fun i _ => hbad i
      _ = _ := by norm_num
  apply (div_le_iff₀ (by positivity)).2
  nlinarith

theorem tripleMarginal_truncateTripleWeights_le {w : (Fin 3 → α) → ℝ}
    {μ g : α → ℝ} {K : ℝ} (hK : 1 ≤ K) (hw : ∀ t, 0 ≤ w t)
    (hμ : ∀ x, 0 ≤ μ x) (hmarg : ∀ i x, tripleMarginal w i x = g x * μ x)
    (i : Fin 3) (x : α) :
    tripleMarginal (truncateTripleWeights w g K) i x ≤ μ x / 2 := by
  classical
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  by_cases hx : g x ≤ 6 * K
  · calc
      _ ≤ (tripleMarginal w i x) / (12 * K) := by
        simp only [tripleMarginal, div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro t _
        split_ifs with hi
        · unfold truncateTripleWeights
          split_ifs
          · rfl
          · exact mul_nonneg (hw t) (by positivity)
        · simp
      _ ≤ _ := by
        rw [hmarg, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hx (hμ x)]
  · have hzero : tripleMarginal (truncateTripleWeights w g K) i x = 0 := by
      unfold tripleMarginal
      apply Finset.sum_eq_zero
      intro t _
      unfold truncateTripleWeights
      split_ifs with hi ht
      · exact (hx (by simpa only [hi] using ht i)).elim
      · rfl
      · rfl
    rw [hzero]
    exact div_nonneg (hμ x) (by norm_num)

open Classical in
/-- Finite marginal completion. The final law has the target marginal at every coordinate,
and every outcome of positive weight is either constant or injective and retained. -/
theorem completeTripleWeights_spec {w : (Fin 3 → α) → ℝ} {μ g γ : α → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hw : ∀ t, 0 ≤ w t) (hw_sum : ∑ t, w t = 1)
    (hμ : ∀ x, 0 ≤ μ x) (hγ_sum : ∑ x, γ x = 1)
    (hγ : ∀ x, μ x / 2 ≤ γ x) (hs : SymmetricTripleWeights w)
    (hmarg : ∀ i x, tripleMarginal w i x = g x * μ x)
    (hmoment : ∑ x, g x ^ 2 * μ x ≤ K)
    (hinj : ∀ t, w t ≠ 0 → Function.Injective t) :
    let law := completeTripleWeights w g γ K
    (∀ t, 0 ≤ law t) ∧ (∑ t, law t = 1) ∧
      (∀ i x, tripleMarginal law i x = γ x) ∧
      (∀ t, law t ≠ 0 →
        (∃ x, t = Function.const (Fin 3) x) ∨
          (w t ≠ 0 ∧ Function.Injective t ∧ ∀ i, g (t i) ≤ 6 * K)) ∧
      (∑ t, (if Function.Injective t then law t else 0)) = ∑ t, truncateTripleWeights w g K t ∧
      1 / (24 * K) ≤ ∑ t, truncateTripleWeights w g K t := by
  classical
  intro law
  let τ := truncateTripleWeights w g K
  let r := fun x => γ x - tripleMarginal τ 0 x
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hτ (t) : 0 ≤ τ t := by
    change 0 ≤ truncateTripleWeights w g K t
    unfold truncateTripleWeights
    split_ifs
    · exact div_nonneg (hw t) (by positivity)
    · exact le_rfl
  have hr (x) : 0 ≤ r x := sub_nonneg.mpr <|
    (tripleMarginal_truncateTripleWeights_le hK hw hμ hmarg 0 x).trans (hγ x)
  have hc (t) : 0 ≤ constantTripleWeights r t := by
    unfold constantTripleWeights
    split_ifs <;> simp [hr]
  have he (t) : law t = τ t + constantTripleWeights r t := rfl
  have ht_support (t) (ht : τ t ≠ 0) : w t ≠ 0 ∧ ∀ i, g (t i) ≤ 6 * K := by
    change truncateTripleWeights w g K t ≠ 0 at ht
    unfold truncateTripleWeights at ht
    split_ifs at ht with hkeep
    · exact ⟨fun hz => ht (by simp [hz]), hkeep⟩
    · exact (ht rfl).elim
  have hexact (i) (x) : tripleMarginal law i x = γ x := by
    calc
      tripleMarginal law i x = tripleMarginal τ i x +
          tripleMarginal (constantTripleWeights r) i x := by
        unfold tripleMarginal
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _
        simp only [he]
        split_ifs <;> simp
      _ = γ x := by
        rw [tripleMarginal_constantTripleWeights,
          tripleMarginal_eq_of_symmetric (symmetric_truncateTripleWeights hs g K) i 0 x]
        dsimp [r, τ]
        linarith
  refine ⟨fun t => by rw [he]; exact add_nonneg (hτ t) (hc t), ?_, hexact, ?_, ?_,
    sum_truncateTripleWeights_ge hK hw hw_sum hμ hmarg hmoment⟩
  · rw [← sum_tripleMarginal law 0]
    simp [hexact, hγ_sum]
  · intro t hne
    by_cases hconst : t = Function.const (Fin 3) (t 0)
    · exact Or.inl ⟨t 0, hconst⟩
    · right
      have ht : τ t ≠ 0 := by simpa [he, constantTripleWeights, hconst] using hne
      exact ⟨(ht_support t ht).1, hinj t (ht_support t ht).1, (ht_support t ht).2⟩
  · apply Finset.sum_congr rfl
    intro t _
    split_ifs with hi
    · have hconst : t ≠ Function.const (Fin 3) (t 0) := by
        intro h
        have h01 : (0 : Fin 3) = 1 := hi ((congrFun h 0).trans (congrFun h 1).symm)
        omega
      change law t = τ t
      simp [he, constantTripleWeights, hconst]
    · by_contra ht
      exact hi (hinj t (ht_support t (Ne.symm ht)).1)

end MarginalCompletion

#print axioms completeTripleWeights_spec

end Erdos536

namespace Erdos536

open scoped BigOperators Classical
open Finset

noncomputable section

/-- The order-independent description of a three-point affine line over `𝔽₃`. -/
def IsAffineLine {ι : Type*} (x y z : ι → Fin 3) : Prop :=
  x ≠ y ∧ ∀ i, (x i = y i ∧ y i = z i) ∨ (x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i)

/-- The cap-set input, with cardinality expressed as a fraction of all words. -/
def CapSetBound (κ : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : Finset (ι → Fin 3)),
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ¬ IsAffineLine x y z) →
    (A.card : ℝ) ≤ (3 : ℝ) ^ Fintype.card ι * (3 * κ ^ Fintype.card ι)

private theorem sum_band_weights_mul
    {ι : Type} [Fintype ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    (law factor : (i : ι) → Ω i → ℝ) :
    (∑ s : ∀ i, Ω i, (∏ i, law i (s i)) * ∏ i, factor i (s i)) =
      ∏ i, ∑ t, law i t * factor i t := by
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (t : Ω i) ↦ law i t * factor i t)).symm

/-- The probability that a fixed word has the specified band values factors into the
coordinate marginals. -/
theorem independent_band_marginal
    {ι : Type} [Fintype ι] {Ω V : ι → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (V i)]
    (law : (i : ι) → Ω i → ℝ) (q : (i : ι) → Ω i → Fin 3 → V i)
    (γ : (i : ι) → V i → ℝ)
    (hmarg : ∀ i r v, (∑ t, if q i t r = v then law i t else 0) = γ i v)
    (word : ι → Fin 3) (v : ∀ i, V i) :
    (∑ s : ∀ i, Ω i, if (fun i ↦ q i (s i) (word i)) = v
      then ∏ i, law i (s i) else 0) = ∏ i, γ i (v i) := by
  classical
  calc
    _ = ∑ s : ∀ i, Ω i, (∏ i, law i (s i)) *
          ∏ i, (if q i (s i) (word i) = v i then 1 else (0 : ℝ)) := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : (fun i ↦ q i (s i) (word i)) = v
      · have hv (i : ι) : q i (s i) (word i) = v i := congrFun h i
        simp [hv]
      · have hv : ∃ i, q i (s i) (word i) ≠ v i := by
          simpa only [funext_iff, not_forall] using h
        obtain ⟨i, hi⟩ := hv
        have hprod : (∏ j, (if q j (s j) (word j) = v j then 1 else (0 : ℝ))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
        simp [h, hprod]
    _ = _ := by
      rw [sum_band_weights_mul law (fun i t ↦ if q i t (word i) = v i then 1 else 0)]
      simp_rw [mul_ite, mul_one, mul_zero, hmarg]

/-- The moment of the number of active bands under the independent product law. -/
theorem independent_dimension_moment
    {ι : Type} [Fintype ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    (law : (i : ι) → Ω i → ℝ) (active : (i : ι) → Ω i → Prop)
    [∀ i, DecidablePred (active i)]
    (hnorm : ∀ i, ∑ t, law i t = 1) (κ : ℝ) :
    (∑ s : ∀ i, Ω i, (∏ i, law i (s i)) *
        κ ^ (Finset.univ.filter fun i ↦ active i (s i)).card) =
      ∏ i, (1 - (∑ t, if active i t then law i t else 0) * (1 - κ)) := by
  have hpow (s : ∀ i, Ω i) :
      κ ^ (Finset.univ.filter fun i ↦ active i (s i)).card =
        ∏ i, if active i (s i) then κ else 1 := by
    rw [← Finset.prod_filter, Finset.prod_const]
  simp_rw [hpow]
  rw [sum_band_weights_mul law (fun i t ↦ if active i t then κ else 1)]
  apply Finset.prod_congr rfl
  intro i _
  calc
    _ = ∑ t, (law i t - (if active i t then law i t else 0) * (1 - κ)) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : active i t
      · simp only [ht, ite_true]
        ring
      · simp [ht]
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm]

private theorem weighted_vertex_marginal
    {Ω : Type} [Fintype Ω] (mass : Ω → ℝ) (v : Ω → ℕ) (δ : ℝ)
    (F : Finset ℕ) (hpos : ∀ n ∈ F, 0 < n)
    (hmarg : ∀ n ∈ F, (∑ s, if v s = n then mass s else 0) = δ / n) :
    (∑ s, mass s * (if v s ∈ F then (v s : ℝ) else 0)) = δ * F.card := by
  classical
  have hpart (s : Ω) :
      (if v s ∈ F then (v s : ℝ) else 0) =
        ∑ n ∈ F, if v s = n then (n : ℝ) else 0 := by
    simp [eq_comm]
  simp_rw [hpart, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ n ∈ F, (∑ s, if v s = n then mass s else 0) * (n : ℝ) := by
      simp_rw [Finset.sum_mul, ite_mul, mul_ite, mul_zero, zero_mul]
    _ = ∑ _n ∈ F, δ := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hmarg n hn, div_mul_cancel₀]
      exact_mod_cast (hpos n hn).ne'
    _ = _ := by simp [mul_comm]

/-- A common cutoff weighted by the least vertex dominates the capacity multiplicatively.
The weights model the masses of the integer cutoff intervals under `dx / x²`. -/
private theorem moving_cutoff_bound
    {Ω W : Type} [Fintype Ω] [Fintype W] [Nonempty W]
    (mass : Ω → ℝ) (v : Ω → W → ℕ) (m : Ω → ℕ) (E δ : ℝ)
    (T : Finset ℕ) (weight : ℕ → ℝ) (F : ℕ → Finset ℕ) (cap : Ω → ℝ)
    (hmass : ∀ s, 0 ≤ mass s) (hE : 0 ≤ E)
    (hw : ∀ n ∈ T, 0 ≤ weight n)
    (hprefix : ∀ n ∈ T, ∀ a ∈ F n, 0 < a ∧ a ≤ n)
    (hrange : ∀ s, mass s ≠ 0 → ∀ w, m s ≤ v s w ∧ (v s w : ℝ) ≤ E * (m s : ℝ))
    (htail : ∀ s, (∑ n ∈ T, if m s ≤ n then weight n * (m s : ℝ) else 0) ≤ 1)
    (hcap_nonneg : ∀ s, 0 ≤ cap s)
    (hcap : ∀ s, mass s ≠ 0 → ∀ n, n ∈ T →
      (∑ w, if v s w ∈ F n then (1 : ℝ) else 0) ≤ Fintype.card W * cap s)
    (hmarg : ∀ w n, n ∈ T → ∀ a ∈ F n,
      (∑ s, if v s w = a then mass s else 0) = δ / a) :
    δ * (∑ n ∈ T, weight n * (F n).card) ≤ E * ∑ s, mass s * cap s := by
  classical
  let c : ℝ := Fintype.card W
  have hc : 0 < c := Nat.cast_pos.mpr (Fintype.card_pos (α := W))
  have hpoint (s : Ω) (hs : mass s ≠ 0) (n : ℕ) (hn : n ∈ T) (w : W) :
      weight n * (if v s w ∈ F n then (v s w : ℝ) else 0) ≤
        E * ((if m s ≤ n then weight n * (m s : ℝ) else 0) *
          (if v s w ∈ F n then 1 else 0)) := by
    by_cases hmem : v s w ∈ F n
    · have hmn := (hrange s hs w).1.trans (hprefix n hn (v s w) hmem).2
      simp only [hmem, hmn, ite_true, mul_one]
      rw [← mul_left_comm (weight n)]
      exact mul_le_mul_of_nonneg_left (hrange s hs w).2 (hw n hn)
    · simp [hmem]
  have hrow (s : Ω) (hs : mass s ≠ 0) (n : ℕ) (hn : n ∈ T) :
      (∑ w, weight n * (if v s w ∈ F n then (v s w : ℝ) else 0)) ≤
        E * ((if m s ≤ n then weight n * (m s : ℝ) else 0) * (c * cap s)) := by
    calc
      _ ≤ ∑ w, E * ((if m s ≤ n then weight n * (m s : ℝ) else 0) *
          (if v s w ∈ F n then 1 else 0)) := by
        exact Finset.sum_le_sum fun w _ ↦ hpoint s hs n hn w
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        rw [← Finset.mul_sum]
        have hnonneg : 0 ≤ (if m s ≤ n then weight n * (m s : ℝ) else 0) := by
          split
          · exact mul_nonneg (hw n hn) (Nat.cast_nonneg _)
          · exact le_rfl
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hcap s hs n hn) hnonneg) hE
  have hword (n : ℕ) (hn : n ∈ T) (w : W) :
      (∑ s, mass s * (if v s w ∈ F n then (v s w : ℝ) else 0)) =
        δ * (F n).card :=
    weighted_vertex_marginal mass (fun s ↦ v s w) δ (F n)
      (fun a ha ↦ (hprefix n hn a ha).1) (hmarg w n hn)
  apply le_of_mul_le_mul_left _ hc
  calc
    c * (δ * ∑ n ∈ T, weight n * (F n).card) =
        ∑ n ∈ T, ∑ w : W, weight n * (δ * (F n).card) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Finset.mul_sum, c]
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ = ∑ s, mass s * (∑ n ∈ T, ∑ w,
        weight n * (if v s w ∈ F n then (v s w : ℝ) else 0)) := by
      calc
        _ = ∑ n ∈ T, ∑ w : W, ∑ s,
            weight n * (mass s * (if v s w ∈ F n then (v s w : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro n hn
          apply Finset.sum_congr rfl
          intro w _
          rw [← Finset.mul_sum, hword n hn w]
        _ = _ := by
          simp_rw [Finset.mul_sum]
          conv_lhs =>
            enter [2, n]
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro n _
          apply Finset.sum_congr rfl
          intro w _
          ring
    _ ≤ ∑ s, mass s * (E * ((∑ n ∈ T,
        if m s ≤ n then weight n * (m s : ℝ) else 0) * (c * cap s))) := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : mass s = 0
      · simp [hs]
      apply mul_le_mul_of_nonneg_left _ (hmass s)
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun n hn ↦ hrow s hs n hn
    _ ≤ ∑ s, mass s * (E * (1 * (c * cap s))) := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (htail s) (mul_nonneg hc.le (hcap_nonneg s))) hE) (hmass s)
    _ = c * (E * ∑ s, mass s * cap s) := by
      simp only [one_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring

/-- Averaging over all words gives the same density as averaging over the active words. -/
private theorem active_word_bound
    {ι : Type} [Fintype ι] (active : ι → Prop) [DecidablePred active]
    (v : (ι → Fin 3) → ℕ) (F : Finset ℕ) {κ : ℝ} (hκ : CapSetBound κ)
    (hconst : ∀ x y, (∀ i, active i → x i = y i) → v x = v y)
    (hline : ∀ x y z, IsAffineLine x y z → (∃ i, active i ∧ x i ≠ y i) →
      v x ∈ F → v y ∈ F → v z ∈ F → False) :
    (∑ w, if v w ∈ F then (1 : ℝ) else 0) ≤
      Fintype.card (ι → Fin 3) * (3 * κ ^ (Finset.univ.filter active).card) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd active (fun _ ↦ Fin 3)
  let ext : ({i // active i} → Fin 3) → ι → Fin 3 := fun u ↦ e.symm (u, fun _ ↦ 0)
  have hext (u : {i // active i} → Fin 3) (i : ι) (hi : active i) :
      ext u i = u ⟨i, hi⟩ := by
    simp [ext, e, Equiv.piEquivPiSubtypeProd, hi]
  have hext' (u : {i // active i} → Fin 3) (i : ι) (hi : ¬active i) :
      ext u i = 0 := by
    simp [ext, e, Equiv.piEquivPiSubtypeProd, hi]
  let A : Finset ({i // active i} → Fin 3) := Finset.univ.filter fun u ↦ v (ext u) ∈ F
  have hfree : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ¬ IsAffineLine x y z := by
    intro x hx y hy z hz hxyz
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxyz.1 (funext h)
    have hne : ext x i ≠ ext y i := by
      simpa only [hext _ _ i.property] using hi
    have hfull : IsAffineLine (ext x) (ext y) (ext z) := by
      refine ⟨fun h ↦ hne (congrFun h i), fun j ↦ ?_⟩
      by_cases hj : active j
      · simpa only [hext _ _ hj] using hxyz.2 ⟨j, hj⟩
      · simp [hext' _ _ hj]
    exact hline _ _ _ hfull ⟨i, i.property, hne⟩
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
  have hcount :
      (∑ w : ι → Fin 3, if v w ∈ F then (1 : ℝ) else 0) =
        (A.card : ℝ) * Fintype.card ({i // ¬active i} → Fin 3) := by
    rw [← e.symm.sum_comp (fun w ↦ if v w ∈ F then (1 : ℝ) else 0),
      Fintype.sum_prod_type]
    have hvalue (u : {i // active i} → Fin 3) (w : {i // ¬active i} → Fin 3) :
        v (e.symm (u, w)) = v (ext u) := by
      apply hconst
      intro i hi
      simp [ext, e, Equiv.piEquivPiSubtypeProd, hi]
    simp only [hvalue, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [← Finset.sum_filter]
    simp [A, mul_comm]
  have hcard : Fintype.card (ι → Fin 3) =
      Fintype.card ({i // active i} → Fin 3) * Fintype.card ({i // ¬active i} → Fin 3) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  rw [hcount, hcard, Nat.cast_mul]
  have hbound := hκ {i // active i} A hfree
  rw [Fintype.card_subtype] at hbound
  have hwords : (Fintype.card ({i // active i} → Fin 3) : ℝ) =
      (3 : ℝ) ^ (Finset.univ.filter active).card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype, Nat.cast_pow]
    norm_num
  rw [hwords]
  calc
    _ ≤ ((3 : ℝ) ^ (Finset.univ.filter active).card *
        (3 * κ ^ (Finset.univ.filter active).card)) *
        Fintype.card ({i // ¬active i} → Fin 3) :=
      mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Integrating over the intervals `[n,n+1)` gives reciprocal differences. At the final
cutoff the weight includes the entire tail, where the finite support has saturated. -/
def cutoffWeight (M n : ℕ) : ℝ :=
  if n = M then (n : ℝ)⁻¹ else (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹

private theorem cutoffWeight_nonneg (M n : ℕ) (hn : 0 < n) : 0 ≤ cutoffWeight M n := by
  unfold cutoffWeight
  split
  · positivity
  · exact sub_nonneg.mpr (inv_anti₀ (Nat.cast_pos.mpr hn) (by linarith))

private theorem sum_cutoffWeight (m M : ℕ) (hm : m ≤ M) :
    (∑ n ∈ Finset.Icc m M, cutoffWeight M n) = (m : ℝ)⁻¹ := by
  have hinterval : Finset.Icc m M = insert M (Finset.Ico m M) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hinterval, Finset.sum_insert (by simp)]
  have hsum : (∑ n ∈ Finset.Ico m M, cutoffWeight M n) =
      ∑ n ∈ Finset.Ico m M, ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp [cutoffWeight, (Finset.mem_Ico.mp hn).2.ne]
  have htel (k : ℕ) :
      (∑ n ∈ Finset.range k, ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) =
        (0 : ℝ)⁻¹ - (k : ℝ)⁻¹ := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hsum, Finset.sum_Ico_eq_sub _ hm, htel, htel, cutoffWeight, ite_eq_left rfl]
  ring

private theorem cutoffWeight_tail {m M : ℕ} (hm : 0 < m) (hM : m ≤ M) :
    (∑ n ∈ Finset.Icc 1 M, if m ≤ n then cutoffWeight M n * (m : ℝ) else 0) = 1 := by
  rw [← Finset.sum_filter]
  have hset : (Finset.Icc 1 M).filter (fun n ↦ m ≤ n) = Finset.Icc m M := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hset, ← Finset.sum_mul, sum_cutoffWeight m M hM, inv_mul_cancel₀]
  exact_mod_cast hm.ne'

/-- The support of the product of the bands. -/
def bandProductSupport {ι : Type} [Fintype ι] (S : ι → Finset ℕ) : Finset ℕ :=
  Finset.univ.image fun t : ∀ i, S i ↦ ∏ i, (t i : ℕ)

private def safePrefixes (S : Finset ℕ) (n : ℕ) : Finset (Finset ℕ) :=
  letI := Classical.decPred LcmTriangleFree
  (S.filter fun a ↦ 0 < a ∧ a ≤ n).powerset.filter LcmTriangleFree

private theorem safePrefixes_nonempty (S : Finset ℕ) (n : ℕ) :
    (safePrefixes S n).Nonempty := by
  refine ⟨∅, ?_⟩
  simp [safePrefixes, LcmTriangleFree]

private theorem exists_max_safePrefix (S : Finset ℕ) (n : ℕ) :
    ∃ F ∈ safePrefixes S n, ∀ A ∈ safePrefixes S n, A.card ≤ F.card :=
  (safePrefixes S n).exists_max_image Finset.card (safePrefixes_nonempty S n)

/-- A largest LCM-triangle-free family in the prefix ending at `n`. -/
@[no_expose] def extremalPrefix (S : Finset ℕ) (n : ℕ) : Finset ℕ :=
  Classical.choose (exists_max_safePrefix S n)

theorem extremalPrefix_spec (S : Finset ℕ) (n : ℕ) :
    LcmTriangleFree (extremalPrefix S n) ∧
    (∀ a ∈ extremalPrefix S n, a ∈ S ∧ 0 < a ∧ a ≤ n) ∧
    (∀ A : Finset ℕ, LcmTriangleFree A → (∀ a ∈ A, a ∈ S ∧ 0 < a ∧ a ≤ n) →
      A.card ≤ (extremalPrefix S n).card) := by
  classical
  have h := Classical.choose_spec (exists_max_safePrefix S n)
  change extremalPrefix S n ∈ safePrefixes S n ∧
    (∀ A ∈ safePrefixes S n, A.card ≤ (extremalPrefix S n).card) at h
  have hF := Finset.mem_filter.mp h.1
  refine ⟨hF.2, fun a ha ↦ Finset.mem_filter.mp (Finset.mem_powerset.mp hF.1 ha), ?_⟩
  intro A hfree hA
  apply h.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha ↦ Finset.mem_filter.mpr (hA a ha), hfree⟩

/-- The largest safe cardinality on a finite support, integrated against `δ dx / x²`
by its integer cutoff intervals. -/
def finiteCapacity (S : Finset ℕ) (δ : ℝ) : ℝ :=
  δ * ∑ n ∈ Finset.Icc 1 (S.sup id), cutoffWeight (S.sup id) n * (extremalPrefix S n).card

def bandVertex {ι : Type} [Fintype ι] {S : ι → Finset ℕ}
    (s : ∀ i, Fin 3 → S i) (w : ι → Fin 3) : ℕ :=
  ∏ i, (s i (w i) : ℕ)

def bandActive {ι : Type} {S : ι → Finset ℕ} (i : ι) (t : Fin 3 → S i) : Prop :=
  IsLcmTriangle (t 0) (t 1) (t 2)

private theorem bandVertex_mem {ι : Type} [Fintype ι] {S : ι → Finset ℕ}
    (s : ∀ i, Fin 3 → S i) (w : ι → Fin 3) : bandVertex s w ∈ bandProductSupport S :=
  Finset.mem_image.mpr ⟨fun i ↦ s i (w i), Finset.mem_univ _, rfl⟩

private theorem bandVertex_marginal
    {ι : Type} [Fintype ι] {S : ι → Finset ℕ}
    (law : (i : ι) → (Fin 3 → S i) → ℝ) (δ : ι → ℝ)
    (hcop : ∀ i j, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, Nat.Coprime u v)
    (hmarg : ∀ i r (v : S i), (∑ t, if t r = v then law i t else 0) = δ i / (v : ℕ))
    (w : ι → Fin 3) {a : ℕ} (ha : a ∈ bandProductSupport S) :
    (∑ s : ∀ i, Fin 3 → S i, if bandVertex s w = a then ∏ i, law i (s i) else 0) =
      (∏ i, δ i) / a := by
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha
  have heq (s : ∀ i, Fin 3 → S i) :
      bandVertex s w = (∏ i, (t i : ℕ)) ↔ (fun i ↦ s i (w i)) = t :=
    (injective_prod_of_coprime hcop).eq_iff
  simp_rw [heq]
  rw [independent_band_marginal law (fun _ t r ↦ t r)
    (fun i v ↦ δ i / (v : ℕ)) hmarg w t, Finset.prod_div_distrib, Nat.cast_prod]

/-- The finite random-dimension capacity bound for independent completed bands.
Each band has its own finite support and an exact reciprocal marginal on every label.
The bound on logarithmic range is required on the support of the product law. -/
theorem finite_completed_bands_capacity
    {ι : Type} [Fintype ι] (S : ι → Finset ℕ)
    (law : (i : ι) → (Fin 3 → S i) → ℝ) (δ : ι → ℝ) (κ B : ℝ)
    (hκ₀ : 0 < κ) (_hκ₁ : κ < 1) (hcap : CapSetBound κ)
    (hspos : ∀ i a, a ∈ S i → 0 < a)
    (hcop : ∀ i j, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, Nat.Coprime u v)
    (hnonneg : ∀ i t, 0 ≤ law i t) (hnorm : ∀ i, ∑ t, law i t = 1)
    (hmarg : ∀ i r (v : S i), (∑ t, if t r = v then law i t else 0) = δ i / (v : ℕ))
    (hband : ∀ i t, law i t ≠ 0 →
      ((t 0 : ℕ) = t 1 ∧ (t 1 : ℕ) = t 2) ∨ bandActive i t)
    (hlog : ∀ (s : ∀ i, Fin 3 → S i), (∏ i, law i (s i)) ≠ 0 →
      ∀ w u, Real.log (bandVertex s w) - Real.log (bandVertex s u) ≤ B) :
    finiteCapacity (bandProductSupport S) (∏ i, δ i) ≤
      3 * Real.exp B * ∏ i, (1 - (∑ t, if bandActive i t then law i t else 0) * (1 - κ)) := by
  classical
  let P := bandProductSupport S
  let M := P.sup id
  let mass : (∀ i, Fin 3 → S i) → ℝ := fun s ↦ ∏ i, law i (s i)
  let cap : (∀ i, Fin 3 → S i) → ℝ :=
    fun s ↦ 3 * κ ^ (Finset.univ.filter fun i ↦ bandActive i (s i)).card
  let m : (∀ i, Fin 3 → S i) → ℕ :=
    fun s ↦ (Finset.univ.image (bandVertex s)).min' ⟨bandVertex s (fun _ ↦ 0), by simp⟩
  have hvpos (s : ∀ i, Fin 3 → S i) (w : ι → Fin 3) : 0 < bandVertex s w :=
    Finset.prod_pos fun i _ ↦ hspos i _ (s i (w i)).property
  have hm (s : ∀ i, Fin 3 → S i) : ∃ w, bandVertex s w = m s := by
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (Finset.min'_mem _ _ :
      m s ∈ Finset.univ.image (bandVertex s))
    exact ⟨w, hw⟩
  have hmpos (s : ∀ i, Fin 3 → S i) : 0 < m s := by
    obtain ⟨w, hw⟩ := hm s
    rw [← hw]
    exact hvpos s w
  have hmM (s : ∀ i, Fin 3 → S i) : m s ≤ M := by
    obtain ⟨w, hw⟩ := hm s
    rw [← hw]
    exact Finset.le_sup (f := id) (bandVertex_mem s w)
  have hmin (s : ∀ i, Fin 3 → S i) (w : ι → Fin 3) : m s ≤ bandVertex s w :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  have hrange (s : ∀ i, Fin 3 → S i) (hs : mass s ≠ 0) (w : ι → Fin 3) :
      m s ≤ bandVertex s w ∧ (bandVertex s w : ℝ) ≤ Real.exp B * (m s : ℝ) := by
    refine ⟨hmin s w, ?_⟩
    obtain ⟨u, hu⟩ := hm s
    have hu' : 0 < (m s : ℝ) := by exact_mod_cast hmpos s
    have hw' : 0 < (bandVertex s w : ℝ) := by exact_mod_cast hvpos s w
    have h := Real.exp_le_exp.mpr (hlog s hs w u)
    rw [hu, Real.exp_sub, Real.exp_log hw', Real.exp_log hu'] at h
    exact (div_le_iff₀ hu').mp h
  have hpoint (s : ∀ i, Fin 3 → S i) (hs : mass s ≠ 0) (n : ℕ) :
      (∑ w, if bandVertex s w ∈ extremalPrefix P n then (1 : ℝ) else 0) ≤
        Fintype.card (ι → Fin 3) * cap s := by
    have hb (i : ι) : (((s i 0 : ℕ) = s i 1) ∧ ((s i 1 : ℕ) = s i 2)) ∨
        bandActive i (s i) := by
      apply hband
      intro hi
      apply hs
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    apply active_word_bound (fun i ↦ bandActive i (s i)) _ _ hcap
    · intro x y heq
      apply Finset.prod_congr rfl
      intro i _
      rcases hb i with ⟨h01, h12⟩ | h
      · have hall (r : Fin 3) : (s i r : ℕ) = s i 0 := by
          fin_cases r
          · rfl
          · exact h01.symm
          · exact (h01.trans h12).symm
        exact (hall _).trans (hall _).symm
      · rw [heq i h]
    · intro x y z hline hactive hx hy hz
      have ht := isLcmTriangle_band_products (fun i r ↦ (s i r : ℕ))
        (fun i j hij r t ↦ hcop i j hij _ (s i r).property _ (s j t).property)
        hb x y z hline.2 (by
          obtain ⟨i, hi, hxy⟩ := hactive
          exact ⟨i, hxy, hi⟩)
      exact (extremalPrefix_spec P n).1 _ hx _ hy _ hz ht
  change (∏ i, δ i) * (∑ n ∈ Finset.Icc 1 M,
    cutoffWeight M n * (extremalPrefix P n).card) ≤ _
  calc
    _ ≤ Real.exp B * ∑ s, mass s * cap s := by
      apply moving_cutoff_bound mass bandVertex m (Real.exp B) (∏ i, δ i)
        (Finset.Icc 1 M) (cutoffWeight M) (extremalPrefix P) cap
      · exact fun s ↦ Finset.prod_nonneg fun i _ ↦ hnonneg i (s i)
      · exact (Real.exp_pos B).le
      · exact fun n hn ↦ cutoffWeight_nonneg M n (Finset.mem_Icc.mp hn).1
      · exact fun n _ a ha ↦ ((extremalPrefix_spec P n).2.1 a ha).2
      · exact hrange
      · exact fun s ↦ (cutoffWeight_tail (hmpos s) (hmM s)).le
      · exact fun s ↦ mul_nonneg (by norm_num) (pow_nonneg hκ₀.le _)
      · exact fun s hs n _ ↦ hpoint s hs n
      · exact fun w n _ a ha ↦
          bandVertex_marginal law δ hcop hmarg w ((extremalPrefix_spec P n).2.1 a ha).1
    _ = _ := by
      simp only [mass, cap]
      simp_rw [mul_left_comm _ (3 : ℝ), ← Finset.mul_sum, ← mul_assoc,
        mul_comm (Real.exp B) 3, independent_dimension_moment law bandActive hnorm]

#print axioms independent_band_marginal
#print axioms independent_dimension_moment
#print axioms finite_completed_bands_capacity

end

end Erdos536

open scoped BigOperators

namespace Erdos536

/-- The positive integers at most `t` divisible by none of the primes in `P`,
indexed by their predecessors. -/
def roughIndices (P : Finset ℕ) (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter fun m => ∀ p ∈ P, ¬ p ∣ m + 1

/-- The counting function for the integers coprime to all primes in `P`. -/
def roughCount (P : Finset ℕ) (t : ℕ) : ℕ :=
  (roughIndices P t).card

/-- The change in the fibre bound at the integer `d`. -/
def fibreIncrement (b : ℕ → ℝ) (d : ℕ) : ℝ :=
  b d - b (d - 1)

/-- The sum of the truncated fibre bounds over the admissible cofactors. -/
def fibreSum (P : Finset ℕ) (b : ℕ → ℝ) (N M : ℕ) : ℝ :=
  ∑ m ∈ roughIndices P N, b (min (N / (m + 1)) M)

private theorem sum_fibreIncrement (b : ℕ → ℝ) (hb : b 0 = 0) (k : ℕ) :
    ∑ d ∈ Finset.range k, fibreIncrement b (d + 1) = b k := by
  induction k with
  | zero => simp [hb]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, fibreIncrement, Nat.add_sub_cancel]
      rw [add_comm (b k), sub_add_cancel]

private theorem lt_div_succ_comm (N d m : ℕ) :
    d < N / (m + 1) ↔ m < N / (d + 1) := by
  rw [Nat.lt_iff_add_one_le, Nat.lt_iff_add_one_le,
    Nat.le_div_iff_mul_le (Nat.succ_pos m), Nat.le_div_iff_mul_le (Nat.succ_pos d),
    Nat.mul_comm (d + 1) (m + 1)]

private theorem filter_roughIndices (P : Finset ℕ) (N d : ℕ) :
    (roughIndices P N).filter (fun m => d < N / (m + 1)) =
      roughIndices P (N / (d + 1)) := by
  ext m
  simp only [roughIndices, Finset.mem_filter, Finset.mem_range]
  rw [lt_div_succ_comm N d m]
  exact ⟨fun h => ⟨h.2, h.1.2⟩,
    fun h => ⟨⟨lt_of_lt_of_le h.1 (Nat.div_le_self N (d + 1)), h.2⟩, h.1⟩⟩

/-- Expanding the truncated bounds by increments and exchanging the two finite sums. -/
theorem fibreSum_eq_sum_increments (P : Finset ℕ) (b : ℕ → ℝ) (hb : b 0 = 0) (N M : ℕ) :
    fibreSum P b N M =
      ∑ d ∈ Finset.range M, fibreIncrement b (d + 1) * (roughCount P (N / (d + 1)) : ℝ) := by
  unfold fibreSum
  calc
    _ = ∑ m ∈ roughIndices P N, ∑ d ∈ Finset.range M,
        if d < N / (m + 1) then fibreIncrement b (d + 1) else 0 := by
          apply Finset.sum_congr rfl
          intro m _
          rw [← sum_fibreIncrement b hb, ← Finset.sum_filter]
          congr 1
          ext d
          simp [lt_min_iff, and_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.sum_filter, filter_roughIndices]
      simp [roughCount, mul_comm, nsmul_eq_mul]

/-- A uniform rough-count estimate bounds the truncated fibre sum. The counting
cutoff uses natural division, while the assumed estimate uses real division. -/
theorem fibreSum_le (P : Finset ℕ) (b : ℕ → ℝ) (hb : b 0 = 0) (hmono : Monotone b)
    (N M : ℕ) (C δ : ℝ)
    (hrough : ∀ d : ℕ, 1 ≤ d → d ≤ M →
      (roughCount P (N / d) : ℝ) ≤ C * δ * ((N : ℝ) / (d : ℝ))) :
    fibreSum P b N M ≤ C * (N : ℝ) * δ *
      ∑ d ∈ Finset.range M, fibreIncrement b (d + 1) / ((d + 1 : ℕ) : ℝ) := by
  rw [fibreSum_eq_sum_increments P b hb, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  calc
    _ ≤ fibreIncrement b (d + 1) * (C * δ * ((N : ℝ) / ((d + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (hrough (d + 1) (Nat.succ_le_succ (Nat.zero_le d))
          (Nat.succ_le_of_lt (Finset.mem_range.mp hd)))
        (sub_nonneg.mpr (hmono (Nat.sub_le _ _)))
    _ = _ := by simp only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- A bound in terms of the integer counting cutoff also suffices. -/
theorem fibreSum_le_of_nat_div (P : Finset ℕ) (b : ℕ → ℝ) (hb : b 0 = 0)
    (hmono : Monotone b) (N M : ℕ) (C δ : ℝ) (hCδ : 0 ≤ C * δ)
    (hrough : ∀ d : ℕ, 1 ≤ d → d ≤ M →
      (roughCount P (N / d) : ℝ) ≤ C * δ * ((N / d : ℕ) : ℝ)) :
    fibreSum P b N M ≤ C * (N : ℝ) * δ *
      ∑ d ∈ Finset.range M, fibreIncrement b (d + 1) / ((d + 1 : ℕ) : ℝ) := by
  apply fibreSum_le P b hb hmono N M C δ
  intro d hd hM
  exact (hrough d hd hM).trans (mul_le_mul_of_nonneg_left Nat.cast_div_le hCδ)

#print axioms fibreSum_eq_sum_increments
#print axioms fibreSum_le
#print axioms fibreSum_le_of_nat_div

end Erdos536
