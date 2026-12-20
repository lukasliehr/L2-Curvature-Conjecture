import Curvature.Harmonic.DifferenceProducts.Inverse

/-!
# The nonlinear bound for differences of order at least two

Steps 2 and 3 of `sc:harmonic:ricci-flat-smooth`. The finite product rule
isolates the undifferenced principal coefficient. The same remainder
formula applied to `g g⁻¹ = 1` controls the inverse by induction. Products
of total order at most `m+2` are in L², including the case of two order-m
factors when `m = 2`.
-/

open Filter MeasureTheory Finset
open scoped ENNReal Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates.Difference

variable {V : Region₃} {S : Set (X 3)} {Λ : ℝ} {e : Fin 3} {m a b n k : ℕ}
    {g : X 3 → Mat 3} {P : X 3 → Jet 3} {K : X 3 → Fin 3 → Jet 3}
    {u v : ℝ → Scalar}

/-- The order counts differences and ordinary derivatives together.
Only products can reach order `m+2` in the L² clause. -/
private structure Bounds (S : Set (X 3)) (m a : ℕ) (u : ℝ → Scalar) : Prop where
  two : a ≤ m+2 → Uniform (volume.restrict S) 2 u
  four : a ≤ m → Uniform (volume.restrict S) 4 u
  top : a ≤ m-1 → Uniform (volume.restrict S) ⊤ u

private theorem Bounds.congr (hu : Bounds S m a u)
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), u h =ᵐ[volume.restrict S] v h) : Bounds S m a v :=
  ⟨fun h => (hu.two h).congr he, fun h => (hu.four h).congr he, fun h => (hu.top h).congr he⟩

private theorem Bounds.zero : Bounds S m a (fun _ _ => 0) :=
  ⟨fun _ => uniform_const (MemLp.zero ..), fun _ => uniform_const (MemLp.zero ..),
    fun _ => uniform_const (MemLp.zero ..)⟩

private theorem Bounds.add (hu : Bounds S m a u) (hv : Bounds S m a v) :
    Bounds S m a (fun h x => u h x + v h x) :=
  ⟨fun h => (hu.two h).add (hv.two h) (by norm_num),
    fun h => (hu.four h).add (hv.four h) (by norm_num),
    fun h => (hu.top h).add (hv.top h) le_top⟩

private theorem Bounds.sub (hu : Bounds S m a u) (hv : Bounds S m a v) :
    Bounds S m a (fun h x => u h x - v h x) :=
  ⟨fun h => (hu.two h).sub (hv.two h) (by norm_num),
    fun h => (hu.four h).sub (hv.four h) (by norm_num),
    fun h => (hu.top h).sub (hv.top h) le_top⟩

private theorem Bounds.scale (hu : Bounds S m a u) (c : ℝ) :
    Bounds S m a (fun h x => c * u h x) :=
  ⟨fun h => (hu.two h).const_mul c, fun h => (hu.four h).const_mul c,
    fun h => (hu.top h).const_mul c⟩

private theorem Bounds.sum {ι : Type*} [Fintype ι] {w : ι → ℝ → Scalar}
    (hw : ∀ i, Bounds S m a (w i)) : Bounds S m a (fun h x => ∑ i, w i h x) :=
  ⟨fun h => Controlled.sum (fun i => (hw i).two h) (by norm_num),
    fun h => Controlled.sum (fun i => (hw i).four h) (by norm_num),
    fun h => Controlled.sum (fun i => (hw i).top h) le_top⟩

private theorem Bounds.mul (hu : Bounds S m a u) (hv : Bounds S m b v) (hm : 2 ≤ m) :
    Bounds S m (a+b) (fun h x => u h x * v h x) := by
  constructor
  · intro h
    by_cases ha : a ≤ m-1
    · exact (hu.top ha).mul (hv.two (by omega))
    by_cases hb : b ≤ m-1
    · exact (hu.two (by omega)).mul (hv.top hb)
    haveI : ENNReal.HolderTriple 4 4 2 :=
      ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
    exact (hu.four (by omega)).mul (hv.four (by omega))
  · intro h
    by_cases ha : a ≤ m-1
    · exact (hu.top ha).mul (hv.four (by omega))
    exact (hu.four (by omega)).mul (hv.top (by omega))
  · intro h
    exact (hu.top (by omega)).mul (hv.top (by omega))

/-- The order of an individual scalar field never exceeds `m+1`. -/
private theorem Translated.bounds {f : Scalar} (hf : Translated S e m a f)
    (hn : n+k ≤ m) (ha : n+a ≤ m+1) :
    Bounds S m (n+a) (fun h x => delta e h n f (x + k • (h • axis e))) :=
  ⟨fun _ => (hf n k hn).1 ha, (hf n k hn).2.1, (hf n k hn).2.2⟩

/-- All the translates needed after applying the ordered product formula. -/
private def Factors (S : Set (X 3)) (e : Fin 3) (m a : ℕ) (f : Scalar) : Prop :=
  ∀ n k, n+k ≤ m → Bounds S m (n+a) (fun h x => delta e h n f (x + k • (h • axis e)))

variable {f w : Scalar}

/-- This estimate uses strictly fewer than n differences of the right
factor, even when it is evaluated at the furthest allowed translate. -/
private theorem Factors.remainder (hf : Factors S e m a f) (hm : 2 ≤ m) (hn : n+k ≤ m)
    (hw : ∀ r t, r < n → r+t ≤ m →
      Bounds S m (r+b) (fun h x => delta e h r w (x + t • (h • axis e)))) :
    Bounds S m (n+(a+b)) (fun h x =>
      delta e h n (fun y => f y * w y) (x + k • (h • axis e)) -
        f (x + k • (h • axis e)) * delta e h n w (x + k • (h • axis e))) := by
  simp only [delta_mul_sub]
  refine Bounds.sum ?_
  intro t
  have ht := t.isLt
  have h₁ := hf (t.val+1) k (by omega)
  have h₂ := hw (n-(t.val+1)) (k+(t.val+1)) (by omega) (by omega)
  have he : t.val+1+a+(n-(t.val+1)+b) = n+(a+b) := by omega
  simpa only [he, add_smul, ← add_assoc (G := X 3)] using
    (h₁.mul h₂ hm).scale (n.choose (t.val+1))

private theorem Factors.mul (hf : Factors S e m a f) (hw : Factors S e m b w)
    (hm : 2 ≤ m) : Factors S e m (a+b) (fun y => f y * w y) := by
  intro n k hn
  have hr := hf.remainder hm hn (b := b) (w := w) (fun r t _ => hw r t)
  have hp := (hf 0 k (by omega)).mul (hw n k hn) hm
  simp only [show 0+a+(n+b) = n+(a+b) by omega, delta_zero] at hp
  simpa only [sub_add_cancel] using hr.add hp

private theorem inverse_zero (hc : Comparable V Λ g) (hs : IsCompact S) (ho : S ⊆ V)
    (e : Fin 3) (k : ℕ) (i j : Fin 3) :
    Bounds S m 0 (fun h x => (g (x + k • (h • axis e)))⁻¹ i j) :=
  ⟨fun _ => uniform_inverse_shift hc hs ho e k i j 2,
    fun _ => uniform_inverse_shift hc hs ho e k i j 4,
    fun _ => uniform_inverse_shift hc hs ho e k i j ⊤⟩

private theorem inverse_factors (hc : Comparable V Λ g) (hs : IsCompact S) (ho : S ⊆ V)
    (hm : 2 ≤ m) (hg : ∀ i j, Translated S e m 0 (fun x => g x i j))
    (i j : Fin 3) : Factors S e m 0 (fun x => (g x)⁻¹ i j) := by
  intro n
  induction n using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    intro k hn
    cases n with
    | zero => exact inverse_zero hc hs ho e k i j
    | succ n =>
      let y := fun (h : ℝ) (x : X 3) => x + k • (h • axis e)
      let B : ℝ → X 3 → Mat 3 := fun h x =>
        Matrix.of fun a b => delta e h (n+1) (fun z => (g z)⁻¹ a b) (y h x)
      have hp (a : Fin 3) : Bounds S m (n+1) (fun h x => (g (y h x) * B h x) a j) := by
        have hid : Bounds S m (n+1)
            (fun h x => delta e h (n+1) (fun z => (g z * (g z)⁻¹) a j) (y h x)) := by
          have he : (fun z => (g z * (g z)⁻¹) a j) =ᵐ[volume.restrict V]
              fun _ => (1 : Mat 3) a j := by
            filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with z hz
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hc.positive z hz).det_pos.ne')]
          refine Bounds.zero.congr ?_
          filter_upwards [eventually_delta_eq hs ho he e (n+1) k] with h hh
          simpa only [delta_const_succ] using hh.symm
        have hr : Bounds S m (n+1)
            (fun h x => delta e h (n+1) (fun z => (g z * (g z)⁻¹) a j) (y h x) -
              (g (y h x) * B h x) a j) := by
          simp only [Matrix.mul_apply, B, Matrix.of_apply, delta_sum, ← sum_sub_distrib]
          refine Bounds.sum ?_
          intro b
          have h₁ : Factors S e m 0 (fun z => g z a b) :=
            fun _ _ ht => (hg a b).bounds ht (by omega)
          exact h₁.remainder hm hn (b := 0) (w := fun z => (g z)⁻¹ b j)
            (fun r t hrt => ih r hrt b j t)
        simpa only [sub_sub_cancel] using hid.sub hr
      have hh := Bounds.sum fun a => ((inverse_zero hc hs ho e k i a).mul (hp a) hm)
      rw [zero_add] at hh
      refine hh.congr ?_
      filter_upwards [eventually_shift_mem hs ho e k] with h hsub
      filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
      change ((g (y h x))⁻¹ * (g (y h x) * B h x)) i j = B h x i j
      rw [← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hc.positive _ (hsub x hx)).det_pos.ne'),
        Matrix.one_mul]

theorem translated_inverse (hc : Comparable V Λ g) (hs : IsCompact S) (ho : S ⊆ V)
    (hm : 2 ≤ m) (hg : ∀ i j, Translated S e m 0 (fun x => g x i j))
    (i j : Fin 3) : Translated S e m 0 (fun x => (g x)⁻¹ i j) := by
  intro n k hn
  have hb := inverse_factors hc hs ho hm hg i j n k hn
  exact ⟨fun h => hb.two (by omega), hb.four, hb.top⟩

/-- In a monomial of bidegree (a,b), the b first derivative slots
contribute b to the order before any differences are applied. -/
private theorem degree_factors (hc : Comparable V Λ g) (hs : IsCompact S) (ho : S ⊆ V)
    (hm : 2 ≤ m) (hg : ∀ i j, Translated S e m 0 (fun x => g x i j))
    (hp : ∀ r i j, Translated S e m 1 (fun x => P x r i j))
    {F : Mat 3 → Jet 3 → ℝ} (hF : Bidegree a b F) :
    Factors S e m b (fun x => F (g x)⁻¹ (P x)) := by
  induction hF with
  | matrix i j => exact inverse_factors hc hs ho hm hg i j
  | jet r i j => exact fun _ _ ht => (hp r i j).bounds ht (by omega)
  | scale c _ ih =>
    intro n k hn
    simp only [delta_const_mul]
    exact (ih n k hn).scale c
  | add _ _ h₁ h₂ =>
    intro n k hn
    simp only [delta_add]
    exact (h₁ n k hn).add (h₂ n k hn)
  | sub _ _ h₁ h₂ =>
    intro n k hn
    simp only [delta_sub]
    exact (h₁ n k hn).sub (h₂ n k hn)
  | sum _ ih =>
    intro n k hn
    simp only [delta_sum]
    exact Bounds.sum fun i => ih i n k hn
  | mul _ _ h₁ h₂ => exact h₁.mul h₂ hm

theorem uniform_Q (hc : Comparable V Λ g) (hs : IsCompact S) (ho : S ⊆ V)
    (hm : 2 ≤ m) (hg : ∀ i j, Translated S e m 0 (fun x => g x i j))
    (hp : ∀ r i j, Translated S e m 1 (fun x => P x r i j)) (i j : Fin 3) :
    Uniform (volume.restrict S) 2
      (fun h x => delta e h m (fun y => Q (g y)⁻¹ (P y) i j) x) := by
  have hb := degree_factors hc hs ho hm hg hp (Q_degree i j) m 0 le_rfl
  simpa only [zero_smul, add_zero] using hb.two le_rfl

/-- All the terms in which at least one difference hits the principal
coefficient. The Hessian bounds are needed only through order `m-1`. -/
theorem uniform_principal_remainder (hc : Comparable V Λ g) (hs : IsCompact S) (ho : S ⊆ V)
    (hm : 2 ≤ m) (hg : ∀ i j, Translated S e m 0 (fun x => g x i j))
    (hk : ∀ a b i j, Translated S e m 2 (fun x => K x a b i j)) (i j : Fin 3) :
    Uniform (volume.restrict S) 2
      (fun h x => delta e h m (fun y => principal (g y)⁻¹ (K y) i j) x -
        ∑ a, ∑ b, (g x)⁻¹ a b * delta e h m (fun y => K y a b i j) x) := by
  simp only [principal, delta_sum, ← sum_sub_distrib]
  refine Controlled.sum (fun a => Controlled.sum (fun b => ?_) (by norm_num)) (by norm_num)
  have he := (inverse_factors hc hs ho hm hg a b).remainder hm (n := m) (k := 0)
    le_rfl (b := 2) (w := fun y => K y a b i j)
    (fun r t hrt ht => (hk a b i j).bounds ht (by omega))
  simpa only [zero_smul, add_zero] using he.two le_rfl

/-- The order-m nonlinear estimate of Lemma 17.32 for `m ≥ 2`. No
derivative of an a.e. representative of the equation is needed. -/
theorem uniform_principal (hc : Comparable V Λ g) (hs : IsCompact S) (ho : S ⊆ V)
    (he : ∀ᵐ x ∂volume.restrict V, ∀ i j,
      principal (g x)⁻¹ (K x) i j = 2 * Q (g x)⁻¹ (P x) i j)
    (hm : 2 ≤ m) (hg : ∀ i j, Translated S e m 0 (fun x => g x i j))
    (hp : ∀ a i j, Translated S e m 1 (fun x => P x a i j))
    (hk : ∀ a b i j, Translated S e m 2 (fun x => K x a b i j)) (i j : Fin 3) :
    Uniform (volume.restrict S) 2
      (fun h x => ∑ a, ∑ b, (g x)⁻¹ a b * delta e h m (fun y => K y a b i j) x) := by
  have hQ := uniform_Q hc hs ho hm hg hp i j
  have hd : Uniform (volume.restrict S) 2
      (fun h x => delta e h m (fun y => principal (g y)⁻¹ (K y) i j) x) := by
    refine (hQ.const_mul 2).congr ?_
    have he' : (fun x => 2 * Q (g x)⁻¹ (P x) i j) =ᵐ[volume.restrict V]
        (fun x => principal (g x)⁻¹ (K x) i j) := he.mono fun _ hx => (hx i j).symm
    simpa only [zero_smul, add_zero, delta_const_mul] using eventually_delta_eq hs ho he' e m 0
  have hr := uniform_principal_remainder hc hs ho hm hg hk i j
  simpa only [sub_sub_cancel] using hd.sub hr (by norm_num)

end Curvature.RicciCoordinates.Difference
