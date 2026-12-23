import Curvature.Optical.FixedFace.Traces.Connection
import Curvature.Optical.FixedFace.Traces.Lapse
import Curvature.Optical.FixedFace.Traces.Magnitudes
import Curvature.Optical.FixedFace.Traces.Norms

/-!
# Ordinary incoming estimates on a normalized face

Theorem `st:a19-ordinary-incoming:estimates`. The trace lemma bounds the total length of the seven
fields, which dominates every magnitude except that of `Bb`. The corrected transport of
`q_b = Bb-bν` with the primitive of `nρ` bounds the increments of `q_b`, and the two cap norms
supply its initial value. The constant is an explicit function of `K`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Traces

open Sharp (X slab tx)
open RaySup (Base strip maximum dt)

/-! ### Auxiliary norm inequalities -/

section Norms

variable {S c : ℝ} {f g : Base → ℝ}

private theorem ofReal_sum {u v : ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : u ≤ ENNReal.ofReal x) (hv : v ≤ ENNReal.ofReal y) : u + v ≤ ENNReal.ofReal (x+y) :=
  (add_le_add hu hv).trans_eq (ENNReal.ofReal_add hx hy).symm

private theorem ofReal_scale {u : ℝ≥0∞} {x : ℝ} (hc : 0 ≤ c) (hu : u ≤ ENNReal.ofReal x) :
    ENNReal.ofReal c * u ≤ ENNReal.ofReal (c*x) :=
  (mul_le_mul_right hu _).trans_eq (ENNReal.ofReal_mul hc).symm

private theorem family_sum {n : ℕ} {u : Fin n → ℝ≥0∞} {x : ℝ}
    (h : ∀ i, u i ≤ ENNReal.ofReal x) : ∑ i, u i ≤ ENNReal.ofReal (n*x) := by
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq ?_
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ENNReal.ofReal_mul n.cast_nonneg,
    ENNReal.ofReal_natCast]

/-- Minkowski's inequality for a magnitude below the sum of three others. -/
theorem three_bound {Y : Type*} [MeasurableSpace Y] {m : Measure Y} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g₁ g₂ g₃ : Y → ℝ≥0∞} (h₁ : AEMeasurable g₁ m) (h₂ : AEMeasurable g₂ m)
    (h₃ : AEMeasurable g₃ m) (h : ∀ y, f y ≤ g₁ y + g₂ y + g₃ y) {x y z : ℝ≥0∞}
    (hx : eLpNorm g₁ p m ≤ x) (hy : eLpNorm g₂ p m ≤ y) (hz : eLpNorm g₃ p m ≤ z) :
    eLpNorm f p m ≤ x + y + z := by
  have h' : eLpNorm f p m ≤ eLpNorm (g₁ + g₂ + g₃) p m :=
    eLpNorm_mono_enorm fun y => by
      rw [enorm_eq_self,enorm_eq_self]
      exact h y
  exact h'.trans ((eLpNorm_add_le (h₁.add h₂).aestronglyMeasurable h₃.aestronglyMeasurable
    hp).trans (add_le_add ((eLpNorm_add_le h₁.aestronglyMeasurable h₂.aestronglyMeasurable
      hp).trans (add_le_add hx hy)) hz))

private theorem slab_mono (hf : ContinuousOn f (strip S)) (hc : 0 ≤ c)
    (h : ∀ z ∈ strip S, |g z| ≤ c * |f z|) (p : ℝ≥0∞) :
    eLpNorm g p (slab S) ≤ ENNReal.ofReal c * eLpNorm f p (slab S) :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (RaySup.measurable hf) (ae_strip.mono fun z hz => by
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (h z hz))

theorem trace_parts {K : ℝ} (P : PlaneEnergy K S) (f : Base → ℝ) :
    eLpNorm (maximum S f) 2 volume ≤ traceSize P f ∧ tx S 2 8 f ≤ traceSize P f ∧
      eLpNorm f 4 P.μ ≤ traceSize P f ∧ sect P f ≤ traceSize P f :=
  ⟨le_add_right (le_add_right (le_add_right (le_add_right le_rfl))),
    le_add_right (le_add_right (le_add_left le_rfl)),le_add_right (le_add_left le_rfl),
    le_add_left le_rfl⟩

end Norms

/-! ### The constants -/

section Constants

variable {K η A : ℝ}

/-- The coefficient of the trace size of the seven fields. -/
def listCost (K : ℝ) : ℝ := traceCost K * K

/-- The coefficient of the data of the corrected transport. -/
def sourceCost (K : ℝ) : ℝ := K + 2*K*(K^2+1)*listCost K^2 + K*listCost K

/-- The coefficient of the mixed ray norm of `Bb`. -/
def rayCost (K : ℝ) : ℝ := (2*K+1)*sourceCost K + K^2 + 2*K*listCost K

/-- The coefficient of the section norms of `Bb`. -/
def sectCost (K : ℝ) : ℝ := K*rayCost K + K*fourCost K (sourceCost K) + K^3 + K*listCost K

/-- The constant of the ordinary incoming estimates. It depends only on `K`. -/
def ordinaryCost (K : ℝ) : ℝ := rayCost K + K + 14*listCost K + sectCost K + 12*K*listCost K

theorem listCost_nonneg (hK : 1 ≤ K) : 0 ≤ listCost K :=
  mul_nonneg (traceCost_pos hK).le (zero_le_one.trans hK)

theorem sourceCost_nonneg (hK : 1 ≤ K) : 0 ≤ sourceCost K := by
  have := listCost_nonneg hK
  unfold sourceCost
  positivity

theorem fourCost_nonneg (hK : 1 ≤ K) (hA : 0 ≤ A) : 0 ≤ fourCost K A := by
  have := (Sharp.PlaneSobolev.C_pos (s := 1/2) ⟨by norm_num,by norm_num⟩).le
  unfold fourCost
  positivity

theorem fourCost_linear (hη : η ∈ Icc (0:ℝ) 1) : fourCost K (A*η) ≤ fourCost K A * η := by
  have h : η^2 ≤ η := by nlinarith [hη.1,hη.2]
  have h' : 0 ≤ 8*√8*A^2 := by positivity
  have := mul_le_mul_of_nonneg_left h h'
  unfold fourCost
  linarith

theorem rayCost_nonneg (hK : 1 ≤ K) : 0 ≤ rayCost K := by
  have := listCost_nonneg hK
  have := sourceCost_nonneg hK
  unfold rayCost
  positivity

theorem sectCost_nonneg (hK : 1 ≤ K) : 0 ≤ sectCost K := by
  have := listCost_nonneg hK
  have := rayCost_nonneg hK
  have := fourCost_nonneg hK (sourceCost_nonneg hK)
  unfold sectCost
  positivity

theorem ordinaryCost_pos (hK : 1 ≤ K) : 0 < ordinaryCost K := by
  have := listCost_nonneg hK
  have := rayCost_nonneg hK
  have := sectCost_nonneg hK
  unfold ordinaryCost
  positivity

end Constants

/-! ### The estimates on a face -/

namespace Face

open ClosedData (times includeInterior)
open NormalFoliation (Data)
open scoped Curvature.NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {K S η : ℝ}
    {a : Data (E := E) (times 0 S) M} (H : Face K S a)

/-- The geometric and coordinate measures differ by the factor `K` in every norm used here. -/
theorem convert {G : Type*} [NormedAddCommGroup G] {p : ℝ≥0∞} (hp : 1 ≤ p.toReal) :
    (∀ f : Base → G, eLpNorm f p (slab S) ≤ ENNReal.ofReal K * eLpNorm f p H.plane.μ) ∧
    ∀ (t : ℝ) (f : X → G),
      eLpNorm f p (H.plane.area t) ≤ ENNReal.ofReal K * eLpNorm f p volume ∧
      eLpNorm f p volume ≤ ENNReal.ofReal K * eLpNorm f p (H.plane.area t) := by
  have h : ENNReal.ofReal (K ^ (1/p.toReal)) ≤ ENNReal.ofReal K := by
    refine ENNReal.ofReal_le_ofReal ?_
    conv_rhs => rw [← Real.rpow_one K]
    exact Real.rpow_le_rpow_of_exponent_le H.bound ((div_le_one (by linarith)).mpr hp)
  have h' := H.norm_comparison (G := G) p
  exact ⟨fun f => ((h'.1 f).2).trans (by gcongr),fun t f =>
    ⟨((h'.2 t f).1).trans (by gcongr),((h'.2 t f).2).trans (by gcongr)⟩⟩

/-- The null lapse and the corrected derivative satisfy the transport with the source `F_b`. -/
theorem transport : Transport K S (H.read H.optical.qb) (H.read H.optical.b) H.rhoN H.Fb where
  duration := H.time
  smooth_u := H.qb_smooth
  smooth_b := H.b_smooth
  smooth_h := H.rho_smooth
  smooth_F := H.Fb_smooth
  bound _ hz := (abs_of_pos (H.b_pos hz)).trans_le (H.b_range hz).2
  equation _ hz := (dt_eq H.time.1 H.qb_smooth hz).trans (H.qb_time hz)

section Bounds

variable (hη : η ∈ Icc (0:ℝ) 1)
    (hE : ∑ i, H.plane.E₀ (H.ordinary i).2 ≤ ENNReal.ofReal (K*η))
include hE

theorem total_trace : traceSize H.plane H.total ≤ ENNReal.ofReal (listCost K * η) := by
  refine (trace_sum H.plane H.ordinary_cont).trans ?_
  refine (Finset.sum_le_sum fun i _ => trace_energy H.plane (H.ordinary_smooth i)).trans ?_
  rw [← Finset.mul_sum,listCost,mul_assoc]
  exact ofReal_scale (traceCost_pos H.bound).le hE

include hη

/-- The data of the corrected transport. The source is quadratic, and `η² ≤ η`. -/
theorem source_bound {e : ℝ≥0∞} (he : e ≤ ENNReal.ofReal (K*η)) :
    e + eLpNorm H.Fb 2 (slab S) + tx S 1 4 H.Fb + tx S 2 8 (dt S (H.read H.optical.b)) ≤
      ENNReal.ofReal (sourceCost K * η) := by
  have hK : 0 ≤ K := zero_le_one.trans H.bound
  have hη₀ := hη.1
  have hL := listCost_nonneg H.bound
  have ht := H.total_trace hE
  obtain ⟨-,h₂,h₃,-⟩ := trace_parts H.plane H.total
  have hc := H.total_cont
  have hc₂ : ContinuousOn (fun z => H.total z^2) (strip S) := hc.pow 2
  have hF (z : Base) (hz : z ∈ strip S) : |H.Fb z| ≤ 2*K*|H.total z^2| := by
    rw [abs_of_nonneg (sq_nonneg (H.total z))]
    exact H.Fb_le hz
  have e₁ : eLpNorm H.Fb 2 (slab S) ≤ ENNReal.ofReal (2*K*(K*(listCost K*η))^2) := by
    refine (slab_mono hc₂ (by positivity) hF 2).trans (ofReal_scale (by positivity) ?_)
    rw [square_bulk,ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' (((H.convert (p := 4) (by norm_num)).1 _).trans
      (ofReal_scale hK (h₃.trans ht))) 2
  have e₂ : tx S 1 4 H.Fb ≤ ENNReal.ofReal (2*K*(listCost K*η)^2) := by
    refine (tx_mono hc₂ hF 1 4).trans (ofReal_scale (by positivity) ?_)
    rw [square_mixed,ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' (h₂.trans ht) 2
  have e₃ : tx S 2 8 (dt S (H.read H.optical.b)) ≤ ENNReal.ofReal (K*(listCost K*η)) := by
    refine (tx_mono hc (fun z hz => ?_) 2 8).trans (ofReal_scale hK (h₂.trans ht))
    rw [abs_of_nonneg (H.total_nonneg z)]
    exact H.rate_le hz
  refine (ofReal_sum (by positivity) (by positivity) (ofReal_sum (by positivity) (by positivity)
    (ofReal_sum (by positivity) (by positivity) he e₁) e₂) e₃).trans
      (ENNReal.ofReal_le_ofReal ?_)
  have h : η^2 ≤ η := by nlinarith [hη.1,hη.2]
  have h' : 0 ≤ 2*K*(K^2+1)*listCost K^2 := by positivity
  have := mul_le_mul_of_nonneg_left h h'
  rw [sourceCost]
  linarith

/-- The mixed ray norm and the section norms of `Bb`. -/
theorem incoming (h₀ : eLpNorm (fun y => H.read (act H.optical.B H.optical.b) (0,y)) 2
        (H.plane.area 0) + eLpNorm (fun y => H.read H.optical.qb (0,y)) 4 (H.plane.area 0) ≤
      ENNReal.ofReal (K*η)) (D : Primitive S H.rhoN) (hD : D.size ≤ ENNReal.ofReal (K*η)) :
    eLpNorm (maximum S (H.read (act H.optical.B H.optical.b))) 2 volume ≤
        ENNReal.ofReal (rayCost K * η) ∧
      sect H.plane (H.read (act H.optical.B H.optical.b)) ≤ ENNReal.ofReal (sectCost K * η) := by
  have hK : 0 ≤ K := zero_le_one.trans H.bound
  have hη₀ := hη.1
  have hL := listCost_nonneg H.bound
  have hA := sourceCost_nonneg H.bound
  have hR := rayCost_nonneg H.bound
  have hC := fourCost_nonneg H.bound hA
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr H.time.1.le
  have ht := H.total_trace hE
  obtain ⟨t₁,-,-,t₄⟩ := trace_parts H.plane H.total
  obtain ⟨l₁,l₂⟩ := lapse_traces H.transport D (mul_nonneg hA hη₀) (H.source_bound hη hE hD)
  let B := H.read (act H.optical.B H.optical.b)
  let q := H.read H.optical.qb
  let w (z : Base) : ℝ := H.read H.optical.b z * H.read H.optical.nu z
  let v (z : Base) : ℝ := q z - q (0,z.2)
  have hT := H.total_cont
  have hB : ContinuousOn B (strip S) := H.Bb_smooth.continuousOn
  have hq : ContinuousOn q (strip S) := H.qb_smooth.continuousOn
  have hv : ContinuousOn v (strip S) :=
    hq.sub ((RaySup.slice hq h0).comp continuous_snd).continuousOn
  have hw {z : Base} (hz : z ∈ strip S) : ‖w z‖ₑ ≤ ENNReal.ofReal K * ‖H.total z‖ₑ := by
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hK,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (H.total_nonneg z)]
    exact ENNReal.ofReal_le_ofReal (H.bnu_le hz)
  have he {z : Base} (hz : z ∈ strip S) : q z = B z - w z := H.qb_read hz
  have hr : eLpNorm (maximum S B) 2 volume ≤ ENNReal.ofReal (rayCost K * η) := by
    have hp (y : X) : maximum S B y ≤ maximum S v y + ‖B (0,y)‖ₑ +
        ENNReal.ofReal (2*K) * maximum S H.total y := by
      refine iSup₂_le fun t ht => ?_
      have e : B (t,y) = v (t,y) + B (0,y) + (w (t,y) - w (0,y)) := by
        change _ = q (t,y) - q (0,y) + _ + _
        rw [he ⟨ht,mem_univ _⟩,he ⟨h0,mem_univ _⟩]
        ring
      have m {r : ℝ} (hr : r ∈ Icc 0 S) :
          ‖w (r,y)‖ₑ ≤ ENNReal.ofReal K * maximum S H.total y :=
        (hw ⟨hr,mem_univ _⟩).trans (mul_le_mul_right (RaySup.maximum_ge hr y _) _)
      rw [e]
      refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans
        (add_le_add (RaySup.maximum_ge ht y v) le_rfl)) (enorm_sub_le.trans ?_))
      refine (add_le_add (m ht) (m h0)).trans_eq ?_
      rw [← two_mul,← mul_assoc,ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
    have b₂ : eLpNorm (fun y => ‖B (0,y)‖ₑ) 2 volume ≤ ENNReal.ofReal (K*(K*η)) := by
      rw [eLpNorm_enorm]
      exact ((H.convert (p := 2) (by norm_num)).2 0 _).2.trans
        (ofReal_scale hK (le_self_add.trans h₀))
    have b₃ : eLpNorm (fun y => ENNReal.ofReal (2*K) * maximum S H.total y) 2 volume ≤
        ENNReal.ofReal (2*K*(listCost K*η)) :=
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
        (RaySup.maximum_measurable H.time.1 hT).aestronglyMeasurable
        (.of_forall fun y => by rw [enorm_eq_self,enorm_eq_self])).trans
          (ofReal_scale (by positivity) (t₁.trans ht))
    refine (three_bound one_le_two (RaySup.maximum_measurable H.time.1 hv).aemeasurable
      (RaySup.slice hB h0).measurable.enorm.aemeasurable
      ((RaySup.maximum_measurable H.time.1 hT).const_mul _).aemeasurable hp l₁ b₂ b₃).trans ?_
    refine (ofReal_sum (by positivity) (by positivity) (ofReal_sum (by positivity)
      (by positivity) le_rfl le_rfl) le_rfl).trans_eq (congrArg ENNReal.ofReal ?_)
    rw [rayCost]
    ring
  refine ⟨hr,iSup₂_le fun t ht' => ?_⟩
  have s₂ : eLpNorm (fun y => B (t,y)) 2 (H.plane.area t) ≤ ENNReal.ofReal (K*(rayCost K*η)) :=
    ((H.convert (p := 2) (by norm_num)).2 t _).1.trans (ofReal_scale hK
      ((eLpNorm_mono_enorm fun y => (RaySup.maximum_ge ht' y B).trans_eq
        (enorm_eq_self _).symm).trans hr))
  have s₄ : eLpNorm (fun y => B (t,y)) 4 (H.plane.area t) ≤ ENNReal.ofReal
      (K*(fourCost K (sourceCost K)*η) + K*(K*(K*η)) + K*(listCost K*η)) := by
    have hp (y : X) : ‖B (t,y)‖ₑ ≤ ‖v (t,y)‖ₑ + ‖q (0,y)‖ₑ +
        ENNReal.ofReal K * ‖H.total (t,y)‖ₑ := by
      have e : B (t,y) = v (t,y) + q (0,y) + w (t,y) := by
        change _ = q (t,y) - q (0,y) + _ + _
        rw [he ⟨ht',mem_univ _⟩]
        ring
      rw [e]
      exact (enorm_add_le _ _).trans (add_le_add (enorm_add_le _ _) (hw ⟨ht',mem_univ _⟩))
    have c₁ : eLpNorm (fun y => ‖v (t,y)‖ₑ) 4 (H.plane.area t) ≤
        ENNReal.ofReal (K*(fourCost K (sourceCost K)*η)) := by
      rw [eLpNorm_enorm]
      refine ((H.convert (p := 4) (by norm_num)).2 t _).1.trans (ofReal_scale hK ?_)
      exact ((le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) =>
        eLpNorm (fun y => q (t,y) - q (0,y)) 4 volume) t ht').trans l₂).trans
          (ENNReal.ofReal_le_ofReal (fourCost_linear hη))
    have c₂ : eLpNorm (fun y => ‖q (0,y)‖ₑ) 4 (H.plane.area t) ≤
        ENNReal.ofReal (K*(K*(K*η))) := by
      rw [eLpNorm_enorm]
      exact ((H.convert (p := 4) (by norm_num)).2 t _).1.trans (ofReal_scale hK
        (((H.convert (p := 4) (by norm_num)).2 0 _).2.trans
          (ofReal_scale hK (le_add_self.trans h₀))))
    have c₃ : eLpNorm (fun y => ENNReal.ofReal K * ‖H.total (t,y)‖ₑ) 4 (H.plane.area t) ≤
        ENNReal.ofReal (K*(listCost K*η)) :=
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 4
        (RaySup.slice hT ht').aestronglyMeasurable
        (.of_forall fun y => by rw [enorm_eq_self])).trans
          (ofReal_scale hK ((le_add_self.trans (sect_ge H.plane ht' _)).trans (t₄.trans ht)))
    rw [← eLpNorm_enorm]
    refine (three_bound (by norm_num) (RaySup.slice hv ht').measurable.enorm.aemeasurable
      (RaySup.slice hq h0).measurable.enorm.aemeasurable
      ((RaySup.slice hT ht').measurable.enorm.const_mul _).aemeasurable hp c₁ c₂ c₃).trans ?_
    exact ofReal_sum (by positivity) (by positivity) (ofReal_sum (by positivity)
      (by positivity) le_rfl le_rfl) le_rfl
  refine (ofReal_sum (by positivity) (by positivity) s₂ s₄).trans_eq
    (congrArg ENNReal.ofReal ?_)
  rw [sectCost]
  ring

/-- Ordinary incoming estimates. The seven energies, the two cap norms of `Bb` and `q_b` and the
norms of a primitive of `nρ` control the mixed ray norm of `Bb`, the bulk quartic norms and every
section norm, with a constant depending only on `K`. The final assertion bounds the bulk quartic
norms of `Bb` and `d_P b`. -/
theorem ordinary_estimates
    (h₀ : eLpNorm (fun y => H.read (act H.optical.B H.optical.b) (0,y)) 2 (H.plane.area 0) +
        eLpNorm (fun y => H.read H.optical.qb (0,y)) 4 (H.plane.area 0) ≤ ENNReal.ofReal (K*η))
    (D : Primitive S H.rhoN) (hD : D.size ≤ ENNReal.ofReal (K*η)) :
    eLpNorm (maximum S (H.read (act H.optical.B H.optical.b))) 2 volume +
        ∑ i, (H.plane.E₀ (H.ordinary i).2 +
          eLpNorm (H.plane.length (H.ordinary i).2) 4 H.plane.μ) +
        (∑ i, sect H.plane (H.plane.length (H.ordinary i).2) +
          ∑ i, sect H.plane (H.further i)) ≤ ENNReal.ofReal (ordinaryCost K * η) ∧
      eLpNorm (H.further 0) 4 H.plane.μ + eLpNorm (H.further 1) 4 H.plane.μ ≤
        ENNReal.ofReal (ordinaryCost K * η) := by
  have hK : 0 ≤ K := zero_le_one.trans H.bound
  have hη₀ := hη.1
  have hL := listCost_nonneg H.bound
  have hR := rayCost_nonneg H.bound
  have hS := sectCost_nonneg H.bound
  have ht := H.total_trace hE
  obtain ⟨-,-,t₃,t₄⟩ := trace_parts H.plane H.total
  obtain ⟨b₁,b₂⟩ := H.incoming hη hE h₀ D hD
  have hT := H.total_cont
  have hm (i : Fin 7) (z : Base) (_ : z ∈ strip S) :
      |H.plane.length (H.ordinary i).2 z| ≤ 1 * |H.total z| := by
    rw [one_mul,abs_of_nonneg (H.length_nonneg _ _),abs_of_nonneg (H.total_nonneg z)]
    exact H.le_total i z
  have hone {u : ℝ≥0∞} (hu : u ≤ ENNReal.ofReal (listCost K * η)) :
      ENNReal.ofReal 1 * u ≤ ENNReal.ofReal (listCost K * η) := by
    rwa [ENNReal.ofReal_one,one_mul]
  have e₁ : ∑ i, eLpNorm (H.plane.length (H.ordinary i).2) 4 H.plane.μ ≤
      ENNReal.ofReal ((7:ℕ)*(listCost K*η)) := family_sum fun i =>
    (bulk_mono H.plane hT (hm i) 4).trans (hone (t₃.trans ht))
  have e₂ : ∑ i, sect H.plane (H.plane.length (H.ordinary i).2) ≤
      ENNReal.ofReal ((7:ℕ)*(listCost K*η)) := family_sum fun i =>
    (sect_mono H.plane hT (hm i)).trans (hone (t₄.trans ht))
  have e₃ : ∑ i : Fin 6, sect H.plane (H.further i.succ) ≤
      ENNReal.ofReal ((6:ℕ)*(2*K*(listCost K*η))) := family_sum fun i =>
    (sect_mono H.plane hT (H.further_le i.succ (Fin.succ_ne_zero i))).trans
      (ofReal_scale (by positivity) (t₄.trans ht))
  constructor
  · rw [Finset.sum_add_distrib,Fin.sum_univ_succ (fun i => sect H.plane (H.further i))]
    refine (ofReal_sum (by positivity) (by positivity) (ofReal_sum (by positivity)
      (by positivity) b₁ (ofReal_sum (by positivity) (by positivity) hE e₁))
        (ofReal_sum (by positivity) (by positivity) e₂ (ofReal_sum (by positivity)
          (by positivity) b₂ e₃))).trans_eq (congrArg ENNReal.ofReal ?_)
    rw [ordinaryCost]
    push_cast
    ring
  · have c₁ : eLpNorm (H.further 0) 4 H.plane.μ ≤ ENNReal.ofReal (sectCost K * η) :=
      (bulk_sect H.plane (f := H.further 0) H.Bb_smooth.continuousOn).trans b₂
    have c₂ : eLpNorm (H.further 1) 4 H.plane.μ ≤ ENNReal.ofReal (2*K*(listCost K*η)) :=
      (bulk_mono H.plane hT (H.further_le 1 (by decide)) 4).trans
        (ofReal_scale (by positivity) (t₃.trans ht))
    refine (ofReal_sum (by positivity) (by positivity) c₁ c₂).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ (rayCost K + K + 14*listCost K + 10*K*listCost K) * η := by positivity
    rw [ordinaryCost]
    linarith

/-- The section norms at one time, summed over all fourteen fields. -/
theorem ordinary_section
    (h₀ : eLpNorm (fun y => H.read (act H.optical.B H.optical.b) (0,y)) 2 (H.plane.area 0) +
        eLpNorm (fun y => H.read H.optical.qb (0,y)) 4 (H.plane.area 0) ≤ ENNReal.ofReal (K*η))
    (D : Primitive S H.rhoN) (hD : D.size ≤ ENNReal.ofReal (K*η)) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ∑ i, (eLpNorm (fun y => H.plane.length (H.ordinary i).2 (t,y)) 2 (H.plane.area t) +
        eLpNorm (fun y => H.plane.length (H.ordinary i).2 (t,y)) 4 (H.plane.area t)) +
      ∑ i, (eLpNorm (fun y => H.further i (t,y)) 2 (H.plane.area t) +
        eLpNorm (fun y => H.further i (t,y)) 4 (H.plane.area t)) ≤
          ENNReal.ofReal (ordinaryCost K * η) :=
  (add_le_add (Finset.sum_le_sum fun _ _ => sect_ge H.plane ht _)
    (Finset.sum_le_sum fun _ _ => sect_ge H.plane ht _)).trans
      (le_add_self.trans (H.ordinary_estimates hη hE h₀ D hD).1)

end Bounds

end Face

end Curvature.Optical.FixedFace.Traces
