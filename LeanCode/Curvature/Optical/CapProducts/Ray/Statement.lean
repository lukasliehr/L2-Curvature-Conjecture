import Curvature.Optical.CapProducts.Ray.Source

/-!
# Physical cap transport on the centre rays

Theorem `st:a19-cap-products:ray`. The full derivative of the cap integral `U_J` has the source norm
`Z_J + C E_J(1+k)D_k`, where `Z_J` belongs to the own derivative LJ. One scalar integration on each
ray gives `‖U_J‖_ray ≤ 2Z_J + C E_J D'_k`. For the bare cap `Z_1 = 0`. The weighted source estimate
at the same rank, power and datum then bounds `Z_{G_a}` by `C e_p D'_k`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Aggregation.PhaseTransport (cx rate remainder wave)
open Aggregation.Spectral (angularMul)
open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Buffer Buffer.BufferSlab Buffer.FixedData
open PhaseSlab (pair pair_eq observerBasis observerBasis_ortho size size_nonneg size_sq)

section Pair

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    (D : NormalSlab J E M) {r : ℕ} {p : ℝ × M}

theorem pair_polar (hp : p.1 ∈ J.carrier) (A B : (ℝ × E) [×r]→L[ℝ] ℂ) :
    2 * pair D p A B = size D p (A + B) ^ 2 - size D p A ^ 2 - size D p B ^ 2 := by
  have hb := observerBasis_ortho D hp
  rw [size_sq D hp hb,size_sq D hp hb,size_sq D hp hb,pair_eq D hp hb,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  have h := norm_add_sq_real (A fun i => observerBasis D p (I i))
    (B fun i => observerBasis D p (I i))
  change _ = ‖A (fun i => observerBasis D p (I i)) + B (fun i => observerBasis D p (I i))‖ ^ 2 -
    _ - _
  rw [h]
  ring

end Pair

section Steps

variable {q : RayChoices} {S η : ℝ} (D : RayData q S η) (E : CapDatum D.toFixedData)
  {F F' : Finset ℝ} {J : ℝ × Space → Sphere → ℝ} {e C : ℝ}

/-- The constant of step 1. -/
def sourceConst (q : RayChoices) (F : Finset ℝ) (C : ℝ) : ℝ :=
  √(32/bMinus) * (5*q.Hray*C + 6*√3*(6*q.H)^2*C + volumeConst q F)

theorem sourceConst_nonneg (q : RayChoices) (F : Finset ℝ) (hC : 0 ≤ C) :
    0 ≤ sourceConst q F C := by
  have h1 := volumeConst_nonneg q F
  have h2 := zero_le_one.trans q.one_le_Hray
  unfold sourceConst
  positivity

/-- The source norm `Z_J` of the integral with the own derivative LJ. -/
def ownSource (J : ℝ × Space → Sphere → ℝ) (k : ℕ) : ℝ≥0∞ :=
  D.srcNorm D.ν fun p =>
    ‖E.op _ (D.tensor k fun p θ => ((ownDeriv D.toFixedData J p θ : ℝ) : ℂ)) p‖ₑ

/-- Step 1, `‖V_J‖_src ≤ Z_J + C E_J(1+k)D_k`. -/
theorem rate_source (hC : 0 ≤ C) (H : FixedCap D.toFixedData F' C E.op E.γ)
    (H' : FixedCap D.toFixedData F' C E.radial.op (2*E.γ)) (h : RaySymbol D.toFixedData F J e)
    (hF : ∀ a ∈ F, a ∈ F') (hF' : ∀ a ∈ F, a - 1 ∈ F') (k : ℕ) :
    D.srcNorm D.ν (fun p => ENNReal.ofReal (size D.slab p
      (rate (r := k) D.phase (2^D.j) D.ν J (angularMul E.χ E.h) p))) ≤
        ownSource D E J k + ENNReal.ofReal (sourceConst q F C * e * (1+k) * E.level k) := by
  obtain ⟨G,hG,hGe⟩ := h.lapse hF'
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr D.pos.le
  have he := h.pos.le
  have hL := E.level_nonneg k
  have hη := D.η_mem
  have hcs := D.cs_mem.1
  have hcs1 : D.cs ≤ 1 := by linarith [D.cs_le.1]
  have hR := zero_le_one.trans q.one_le_Hray
  have hH := (FixedInput.H_pos q.toFixedChoices).le
  have hV := volumeConst_nonneg q F
  let c : ℝ := √(32/bMinus)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  let P (p : ℝ × Space) : ℝ≥0∞ := ENNReal.ofReal (endBound D.toBufferSlab D.ν p)
  let A (p : ℝ × Space) : ℝ≥0∞ := ‖E.op _ (D.tensor k fun p θ => ((J p θ : ℝ) : ℂ)) p‖ₑ
  let A' (p : ℝ × Space) : ℝ≥0∞ := (k : ℝ≥0∞) * A p
  let Z (p : ℝ × Space) : ℝ≥0∞ :=
    ‖E.op _ (D.tensor k fun p θ => ((ownDeriv D.toFixedData J p θ : ℝ) : ℂ)) p‖ₑ
  let Q (p : ℝ × Space) : ℝ≥0∞ :=
    ‖E.radial.op _ (D.tensor k fun p θ => ((squared D.toFixedData G p θ : ℝ) : ℂ)) p‖ₑ
  let R (p : ℝ × Space) : ℝ≥0∞ := ENNReal.ofReal (size D.slab p
    (E.op _ (fun p θ => cx (remainder (r := k) D.phase (2^D.j) D.ν J p θ)) p))
  have mP : Measurable ((region S).restrict P) := ofReal_measurable (endBound_continuous D D.ν)
  have mA : Measurable ((region S).restrict A) := array_measurable E h.smooth k
  have mA' : Measurable ((region S).restrict A') := mA.const_mul _
  have mZ : Measurable ((region S).restrict Z) := array_measurable E (ownDeriv_smooth h.smooth) k
  have mQ : Measurable ((region S).restrict Q) :=
    (E.radial.op_borel (hG.squared_amplitude k)).enorm
  have mR : Measurable ((region S).restrict R) :=
    tensor_op_measurable E (remainder_amplitude D h k)
  have mPA : Measurable ((region S).restrict fun p => P p * A' p) := mP.mul mA'
  have mQR : Measurable ((region S).restrict fun p => Q p + R p) := mQ.add mR
  have mZQ : Measurable ((region S).restrict fun p => Z p + (Q p + R p)) := mZ.add mQR
  have h1 : ∀ p ∈ region S, ENNReal.ofReal (size D.slab p
      (rate (r := k) D.phase (2^D.j) D.ν J (angularMul E.χ E.h) p)) ≤
        P p * A' p + (Z p + (Q p + R p)) := fun p hp => by
    have a1 := rate_le D E h.smooth k hp
    have a2 : E.radial.op _ (D.tensor k fun p θ => ((squared D.toFixedData
        (fun p θ => J p θ * (D.b p θ)⁻¹) p θ : ℝ) : ℂ)) p =
          E.radial.op _ (D.tensor k fun p θ => ((squared D.toFixedData G p θ : ℝ) : ℂ)) p :=
      cap_congr E.radial fun θ => congrArg (fun x : ℝ => TransportCap.power k
        (D.components p (D.w p θ)) ((D.slab.length p (D.w p θ)^2 * x : ℝ) : ℂ)) (hGe p hp θ)
    rw [a2] at a1
    have hB := endBound_nonneg D.toBufferSlab D.ν (p := p)
    refine (ENNReal.ofReal_le_ofReal a1).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg hB (by positivity)) (add_nonneg (norm_nonneg _)
        (add_nonneg (norm_nonneg _) (size_nonneg _ _))),
      ENNReal.ofReal_add (norm_nonneg _) (add_nonneg (norm_nonneg _) (size_nonneg _ _)),
      ENNReal.ofReal_add (norm_nonneg _) (size_nonneg _ _),ENNReal.ofReal_mul hB,
      ENNReal.ofReal_mul (Nat.cast_nonneg k),ENNReal.ofReal_natCast,ofReal_norm,ofReal_norm,
      ofReal_norm]
  have h2 : D.srcNorm D.ν (fun p => ENNReal.ofReal (size D.slab p
      (rate (r := k) D.phase (2^D.j) D.ν J (angularMul E.χ E.h) p))) ≤
        D.srcNorm D.ν (fun p => P p * A' p) +
          (D.srcNorm D.ν Z + (D.srcNorm D.ν Q + D.srcNorm D.ν R)) :=
    (rayMixed_mono h1 2 1).trans ((srcNorm_add D.charts mPA mZQ).trans
      (add_le_add le_rfl ((srcNorm_add D.charts mZ mQR).trans
        (add_le_add le_rfl (srcNorm_add D.charts mQ mR)))))
  have hA : D.volNorm A ≤ ENNReal.ofReal (C * e * E.level k) := by
    refine (le_add_self.trans (H.power J e (h.fixed hF) k 0 h0)).trans_eq
      (congrArg ENNReal.ofReal ?_)
    rw [CapDatum.level,base]
    ring
  have hA' : D.volNorm A' ≤ (k : ℝ≥0∞) * D.volNorm A :=
    bulkNorm_multiple D.toFixedData (ENNReal.natCast_ne_top k) fun _ _ => le_rfl
  have h3 : D.srcNorm D.ν (fun p => P p * A' p) ≤
      ENNReal.ofReal (c * (5*q.Hray*η) * (k * (C * e * E.level k))) := by
    refine (D.ray_norms D.ν mP mA').2.2.trans ((mul_le_mul' (mul_le_mul' le_rfl
      (endBound_area D D.ν)) (hA'.trans (mul_le_mul' le_rfl hA))).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg k),
      ← ENNReal.ofReal_mul (mul_nonneg hc (mul_nonneg (by positivity) hη.1.le))]
  have h4 : D.srcNorm D.ν Q ≤
      ENNReal.ofReal (c * (6*√3*(6*q.H*D.cs)^2*C * e * E.level k)) := by
    have a1 : D.volNorm Q ≤ ENNReal.ofReal (6*√3*(6*q.H*D.cs)^2*C * e * E.level k) := by
      refine (le_add_self.trans (H'.square G e hG k 0 h0)).trans_eq (congrArg ENNReal.ofReal ?_)
      rw [CapDatum.level,base]
      ring
    have a2 := D.ray_norms D.ν mP mQ
    rw [ENNReal.ofReal_mul hc]
    exact a2.1.trans (a2.2.1.trans (mul_le_mul' le_rfl a1))
  have h5 : D.srcNorm D.ν R ≤
      ENNReal.ofReal (c * (volumeConst q F * e * D.cs^2 * E.level k)) := by
    have a2 := D.ray_norms D.ν mP mR
    rw [ENNReal.ofReal_mul hc]
    exact a2.1.trans (a2.2.1.trans (mul_le_mul' le_rfl (remainder_volume D E h k)))
  have b1 : 0 ≤ c * (5*q.Hray*η) * (k * (C * e * E.level k)) :=
    mul_nonneg (mul_nonneg hc (mul_nonneg (by positivity) hη.1.le)) (by positivity)
  have b2 : 0 ≤ c * (6*√3*(6*q.H*D.cs)^2*C * e * E.level k) := by positivity
  have b3 : 0 ≤ c * (volumeConst q F * e * D.cs^2 * E.level k) := by positivity
  refine h2.trans ((add_le_add h3 (add_le_add le_rfl (add_le_add h4 h5))).trans ?_)
  rw [add_left_comm,← ENNReal.ofReal_add b2 b3,← ENNReal.ofReal_add b1 (add_nonneg b2 b3)]
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hX : 0 ≤ e * E.level k := mul_nonneg he hL
  have d1 : c * (5*q.Hray*η) * (k * (C * e * E.level k)) ≤
      c * (5*q.Hray*C) * ((1+k) * (e * E.level k)) := by
    calc
      _ = c * (5*q.Hray*C) * (η * k * (e * E.level k)) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hX) (by positivity)
        nlinarith [hη.2]
  have d2 : c * (6*√3*(6*q.H*D.cs)^2*C * e * E.level k) ≤
      c * (6*√3*(6*q.H)^2*C) * ((1+k) * (e * E.level k)) := by
    calc
      _ = c * (6*√3*(6*q.H)^2*C) * (D.cs^2 * (e * E.level k)) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hX) (by positivity)
        nlinarith
  have d3 : c * (volumeConst q F * e * D.cs^2 * E.level k) ≤
      c * volumeConst q F * ((1+k) * (e * E.level k)) := by
    calc
      _ = c * volumeConst q F * (D.cs^2 * (e * E.level k)) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hX) (mul_nonneg hc hV)
        nlinarith
  calc
    _ ≤ c * (5*q.Hray*C) * ((1+k) * (e * E.level k)) +
        (c * (6*√3*(6*q.H)^2*C) * ((1+k) * (e * E.level k)) +
          c * volumeConst q F * ((1+k) * (e * E.level k))) := add_le_add d1 (add_le_add d2 d3)
    _ = _ := by
      rw [sourceConst]
      ring

/-- The constant of step 2. -/
def stepConst (q : RayChoices) (F : Finset ℝ) (C : ℝ) : ℝ :=
  (√bMinus)⁻¹ * C + 2 * sourceConst q F C

theorem stepConst_nonneg (q : RayChoices) (F : Finset ℝ) (hC : 0 ≤ C) : 0 ≤ stepConst q F C := by
  have h1 := sourceConst_nonneg q F hC
  unfold stepConst
  positivity

/-- Step 2, `‖U_J‖_ray ≤ 2Z_J + C E_J(1+k)D_k`. -/
theorem ray_step (hC : 0 ≤ C) (H : FixedCap D.toFixedData F' C E.op E.γ)
    (H' : FixedCap D.toFixedData F' C E.radial.op (2*E.γ)) (h : RaySymbol D.toFixedData F J e)
    (hF : ∀ a ∈ F, a ∈ F') (hF' : ∀ a ∈ F, a - 1 ∈ F') (k : ℕ) :
    D.rayNorm D.ν (fun p => ‖E.op _ (D.tensor k fun p θ => ((J p θ : ℝ) : ℂ)) p‖ₑ) ≤
      ownSource D E J k + ownSource D E J k +
        ENNReal.ofReal (stepConst q F C * e * ((1+k) * E.level k)) := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr D.pos.le
  have he := h.pos.le
  have hL := E.level_nonneg k
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hσ := sourceConst_nonneg q F hC
  let U := wave (r := k) D.phase (2^D.j) D.ν J (angularMul E.χ E.h)
  let V := rate (r := k) D.phase (2^D.j) D.ν J (angularMul E.χ E.h)
  obtain ⟨hU,hV⟩ := fields_continuousOn D E h.smooth k
  have cU : ContinuousOn (fun p => size D.slab p (U p)) (region S) :=
    size_continuousOn D.toFixedData hU
  have cV : ContinuousOn (fun p => size D.slab p (V p)) (region S) :=
    size_continuousOn D.toFixedData hV
  have cW : ContinuousOn (fun p => 2 * pair D.slab p (V p) (U p)) (region S) :=
    (((size_continuousOn D.toFixedData (hV.add hU)).pow 2).sub (cV.pow 2)).sub (cU.pow 2)
      |>.congr fun p hp => pair_polar D.slab hp.1 _ _
  have e1 : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ENNReal.ofReal (size D.slab p (U p)) =
      ‖E.op _ (D.tensor k fun p θ => ((J p θ : ℝ) : ℂ)) p‖ₑ := fun p hp => by
    rw [← ofReal_norm]
    exact congrArg ENNReal.ofReal (size_wave E h.smooth ⟨hp,mem_univ _⟩)
  have h1 := ray_bound D.toFixedInput D.ν cU cV cW (fun _ => size_nonneg _ _)
    (fun _ => size_nonneg _ _) (fun p _ => by
      rw [abs_mul,abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left (PhaseSlab.pair_le D.slab _ _) zero_le_two)
    fun x₀ t ht => ray_derivative D E h.smooth k x₀ ht
  have h2 : eLpNorm (fun x => ENNReal.ofReal (size D.slab (0,x) (U (0,x)))) 2
      (PhaseSlab.sliceVolume D.slab 0) ≤ ENNReal.ofReal (C * e * E.level k) := by
    have a1 : (fun x : Space => ENNReal.ofReal (size D.slab (0,x) (U (0,x)))) =
        fun x => ‖E.op _ (D.tensor k fun p θ => ((J p θ : ℝ) : ℂ)) (0,x)‖ₑ :=
      funext fun x => e1 (0,x) h0
    rw [a1]
    refine (le_self_add.trans (H.power J e (h.fixed hF) k 0 h0)).trans_eq
      (congrArg ENNReal.ofReal ?_)
    rw [CapDatum.level,base]
    ring
  have h3 : D.rayNorm D.ν (fun p => ENNReal.ofReal (size D.slab p (U p))) =
      D.rayNorm D.ν fun p => ‖E.op _ (D.tensor k fun p θ => ((J p θ : ℝ) : ℂ)) p‖ₑ :=
    rayMixed_congr e1 2 ⊤
  have h4 := rate_source D E hC H H' h hF hF' k
  rw [← h3]
  refine h1.trans ((add_le_add (mul_le_mul' le_rfl h2) (add_le_add h4 h4)).trans ?_)
  have b1 : 0 ≤ (√bMinus)⁻¹ := by positivity
  have b2 : 0 ≤ (√bMinus)⁻¹ * (C * e * E.level k) := by positivity
  have b3 : 0 ≤ sourceConst q F C * e * (1+k) * E.level k := by positivity
  rw [← ENNReal.ofReal_mul b1,add_add_add_comm,add_left_comm,← ENNReal.ofReal_add b3 b3,
    ← ENNReal.ofReal_add b2 (add_nonneg b3 b3)]
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have b4 : (√bMinus)⁻¹ * (C * e * E.level k) ≤
      (√bMinus)⁻¹ * C * e * ((1+k) * E.level k) := by
    calc
      _ = (√bMinus)⁻¹ * C * e * (1 * E.level k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hL)
        (by positivity)
  rw [stepConst]
  linarith

theorem ownSource_one (k : ℕ) : ownSource D E (fun _ _ => 1) k = 0 := by
  have h1 (p : ℝ × Space) (θ : Sphere) : ownDeriv D.toFixedData (fun _ _ => (1:ℝ)) p θ = 0 := by
    change fderivWithin ℝ (fun _ => (1:ℝ)) _ _ _ = 0
    simp
  have h2 (p : ℝ × Space) : E.op _ (D.tensor k fun p θ =>
      ((ownDeriv D.toFixedData (fun _ _ => (1:ℝ)) p θ : ℝ) : ℂ)) p = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)
    have h3 : TransportCap.power k (D.components p (D.w p (Initial.Differentiate.unit ξ)))
        (0:ℂ) = 0 := by
      ext I
      rw [TransportCap.power_apply,smul_zero]
      rfl
    rw [CapDatum.density,FixedData.tensor,h1,Complex.ofReal_zero]
    exact (congrArg _ h3).trans (smul_zero _)
  rw [ownSource]
  simp only [h2,enorm_zero]
  rw [srcNorm,rayMixed]
  simp

end Steps

/-! ### The theorem -/

/-- The estimate of Theorem `st:a19-cap-products:ray` for the integrals T with the mass N. The norms
are `L²_z L^∞_t` along the rays of the centre ν. -/
def RayBound {q : RayChoices} {S η : ℝ} (D : RayData q S η) (F : Finset ℝ) (C C₁ K : ℝ)
    (T : CapFamily) (N : ℝ) : Prop :=
  ∀ a ∈ F, ∀ n k : ℕ,
    D.rayNorm D.ν (fun p => ‖T _ (D.tensor k fun _ _ => 1) p‖ₑ) +
      ENNReal.ofReal (cutSize D.toFixedData n)⁻¹ * D.rayNorm D.ν (fun p =>
        ‖T _ (D.tensor k fun p θ => ((weightSymbol D.toFixedData a n p θ : ℝ) : ℂ)) p‖ₑ) ≤
          ENNReal.ofReal (C * (C₁*D.cs*Real.exp (K*η))^k * (1+k)^2 * N)

/-- The exponents `F ∪ (F-1) ∪ (F+1) ∪ {-2,-1,0}`. -/
def exponents (F : Finset ℝ) : Finset ℝ :=
  F ∪ F.image (· - 1) ∪ F.image (· + 1) ∪ {-2,-1,0}

theorem mem_exponents {F : Finset ℝ} {a : ℝ} (ha : a ∈ insert (-1) F) :
    a ∈ exponents F ∧ a - 1 ∈ exponents F := by
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact ⟨by simp [exponents],by norm_num [exponents]⟩
  · refine ⟨?_,?_⟩ <;> simp only [exponents,Finset.mem_union]
    · exact Or.inl (Or.inl (Or.inl ha))
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ ha)))

/-- Theorem `st:a19-cap-products:ray`. For the fixed choices and a finite list F there are constants
`C, C₁, K ≥ 1` such that for every ray datum with `0 < η ≤ 1/64`, all powers and ranks and every
`a ∈ F ∪ {-1}` the cap integrals of `w^{⊗k}` and `G_a w^{⊗k}` satisfy the ray estimate with the mass
`γ_ν(h)`. A Borel multiplier on the annular cap which is bounded by s there and extended by zero
costs at most s. -/
theorem ray_transport (q : RayChoices) (F : Finset ℝ) : ∃ C C₁ K : ℝ, 1 ≤ C ∧ 1 ≤ C₁ ∧ 1 ≤ K ∧
    ∀ {S η : ℝ} (D : RayData q S η) (E : CapDatum D.toFixedData), η ≤ 1/64 →
      RayBound D (insert (-1) F) C C₁ K E.op E.γ ∧
      ∀ (m : Space → ℂ) (s : ℝ) (hm : Measurable (D.sector.restrict m))
        (hs : ∀ ξ ∈ D.sector, ‖m ξ‖ ≤ s),
          RayBound D (insert (-1) F) C C₁ K (E.multiple m s hm hs).op (s*E.γ) := by
  obtain ⟨C₀,hC₀,H₀⟩ := fixed_caps q.toFixedChoices (exponents F)
  obtain ⟨Cw,B₁,hCw,hB₁,Hw⟩ := weighted_sources q (insert (-1) F)
  have hC0 : 0 ≤ C₀ := zero_le_one.trans hC₀
  have hCw0 : 0 ≤ Cw := zero_le_one.trans hCw
  let K₁ := stepConst q (insert (-1) F) C₀
  have hK₁ : 0 ≤ K₁ := stepConst_nonneg q _ hC0
  let C₁ := max (6*q.H) B₁
  have hH := q.one_le_H
  have hC₁ : 1 ≤ C₁ := (by linarith : (1:ℝ) ≤ 6*q.H).trans (le_max_left _ _)
  let C := max 1 (2*K₁ + 2*Cw*(K₁+1))
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hB0 : 0 ≤ B₁ := (by positivity : 0 ≤ 6*q.H*Real.exp (5*q.Hray)).trans hB₁
  have main : ∀ {S η : ℝ} (D : RayData q S η) (E : CapDatum D.toFixedData), η ≤ 1/64 →
      RayBound D (insert (-1) F) C C₁ (5*q.Hray) E.op E.γ := by
    intro S η D E hη a ha n k
    obtain ⟨H,H',-⟩ := H₀ D.toFixedData E
    have hcs := D.cs_mem.1
    have hγ := E.γ_nonneg
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hs := cutSize_pos D.toFixedData n
    let L : ℝ := (C₁*D.cs)^k * (1+k)^2 * E.γ
    have hL : 0 ≤ L := by positivity
    have l1 : (1+k) * E.level k ≤ L := by
      have a1 : base D.toFixedData ^ k ≤ (C₁*D.cs)^k :=
        pow_le_pow_left₀ (base_pos D.toFixedData).le
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hcs.le) k
      calc
        _ = base D.toFixedData ^ k * (1+k)^2 * E.γ := by
          rw [CapDatum.level]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a1 (sq_nonneg _)) hγ
    have l2 : (B₁*D.cs)^k * E.γ ≤ L := by
      have a1 : (B₁*D.cs)^k ≤ (C₁*D.cs)^k := pow_le_pow_left₀ (mul_nonneg hB0 hcs.le)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hcs.le) k
      have a2 : (1:ℝ) ≤ (1+k)^2 := by nlinarith
      calc
        _ ≤ (C₁*D.cs)^k * E.γ := mul_le_mul_of_nonneg_right a1 hγ
        _ = (C₁*D.cs)^k * 1 * E.γ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a2 (by positivity)) hγ
    have r1 : D.rayNorm D.ν (fun p => ‖E.op _ (D.tensor k fun _ _ => 1) p‖ₑ) ≤
        ENNReal.ofReal (K₁ * L) := by
      have a1 := ray_step D E hC0 H H' (RaySymbol.one (F := insert (-1) F))
        (fun a ha => (mem_exponents ha).1) (fun a ha => (mem_exponents ha).2) k
      rw [ownSource_one,add_zero,zero_add] at a1
      simp only [Complex.ofReal_one] at a1
      refine a1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left l1 hK₁
    have r2 : ownSource D E (weightSymbol D.toFixedData a n) k ≤
        ENNReal.ofReal (Cw * cutSize D.toFixedData n * ((K₁+1) * L)) := by
      refine (Hw D E hη a ha n k).trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg hCw0 hs.le)]
      refine mul_le_mul' le_rfl ((add_le_add r1 (ENNReal.ofReal_le_ofReal l2)).trans_eq ?_)
      rw [← ENNReal.ofReal_add (mul_nonneg hK₁ hL) hL]
      exact congrArg ENNReal.ofReal (by ring)
    have r3 : D.rayNorm D.ν (fun p => ‖E.op _ (D.tensor k fun p θ =>
        ((weightSymbol D.toFixedData a n p θ : ℝ) : ℂ)) p‖ₑ) ≤
          ENNReal.ofReal (cutSize D.toFixedData n * ((K₁ + 2*Cw*(K₁+1)) * L)) := by
      have a1 := ray_step D E hC0 H H' (RaySymbol.weight ha n)
        (fun a ha => (mem_exponents ha).1) (fun a ha => (mem_exponents ha).2) k
      have a2 : 0 ≤ Cw * cutSize D.toFixedData n * ((K₁+1) * L) := by positivity
      refine a1.trans ((add_le_add (add_le_add r2 r2) (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left l1 (mul_nonneg hK₁ hs.le)))).trans_eq ?_)
      rw [← ENNReal.ofReal_add a2 a2,← ENNReal.ofReal_add (add_nonneg a2 a2)
        (mul_nonneg (mul_nonneg hK₁ hs.le) hL)]
      exact congrArg ENNReal.ofReal (by ring)
    refine (add_le_add r1 (mul_le_mul' le_rfl r3)).trans ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),inv_mul_cancel_left₀ hs.ne',
      ← ENNReal.ofReal_add (mul_nonneg hK₁ hL) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have x1 : (1:ℝ) ≤ Real.exp (5*q.Hray*η) := Real.one_le_exp
      (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans q.one_le_Hray)) D.η_mem.1.le)
    have x2 : (C₁*D.cs)^k ≤ (C₁*D.cs*Real.exp (5*q.Hray*η))^k :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) x1) k
    calc
      _ = (2*K₁ + 2*Cw*(K₁+1)) * L := by ring
      _ ≤ C * L := mul_le_mul_of_nonneg_right (le_max_right _ _) hL
      _ = C * ((C₁*D.cs)^k * ((1+k)^2 * E.γ)) := by ring
      _ ≤ C * ((C₁*D.cs*Real.exp (5*q.Hray*η))^k * ((1+k)^2 * E.γ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right x2 (by positivity)) hC
      _ = _ := by ring
  refine ⟨C,C₁,5*q.Hray,le_max_left _ _,hC₁,by linarith [q.one_le_Hray],fun {S η} D E hη =>
    ⟨main D E hη,fun m s hm hs a ha n k => (main D (E.multiple m s hm hs) hη a ha n k).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩⟩
  have hcs := D.cs_mem.1
  exact mul_le_mul_of_nonneg_left (E.multiple_γ m s hm hs) (by positivity)

end Curvature.Optical.CapProducts
