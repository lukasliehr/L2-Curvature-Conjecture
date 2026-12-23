import Curvature.Optical.CapProducts.Slopes

/-!
# Tensor amplitudes with a comparison symbol

Steps 1 and 2 in the proof of Lemma `st:fd136-4:tensor`. A symbol G is given with a comparison `G₀`
which differs from G by `O(E_G δ)` on the own sections and which is a jet of the size `E_G` in the
disk of radius `2δ`. The change from `G w^{⊗k}` to `G₀ W^{⊗k}` is bounded by the coarea estimate
with `Λδ² ≤ 1`. For the second amplitude the estimate for scalar amplitudes is applied to each of
the `3^k` components, which are jets of the order `(k+1)K`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Angular (Space Sphere)
open AngularGeometry.NormalSlab (diff)
open Buffer Buffer.FixedData
open Initial.CapArea (Frame Plane chart)
open PhaseSlab (joint_continuous joint_b du_joint du_pair metric_slice)
open TransportCap (power power_apply power_norm power_add power_continuous)

variable {q : FixedChoices} {S η : ℝ} (D : FixedData q S η) {t : ℝ}

/-! ### Joint measurability -/

section Borel

theorem lapse_measurable : Measurable fun z : ↥(region S) × Sphere => D.b z.1 z.2 :=
  (joint_continuous (P := D.phase) joint_b).measurable

theorem frame_measurable (i : Fin 3) : Measurable fun p : ↥(region S) => D.frame.E i p :=
  measurable_snd.comp (vec_measurable D i.succ)

theorem metric_measurable : Measurable fun p : ↥(region S) => D.slab.slice p := by
  have h1 : ContinuousOn (fun p => D.slab.slice p) (region S) :=
    fun p hp => ((D.slice_smooth p hp).regular hp).continuousWithinAt
  exact h1.restrict.measurable

theorem coord_normal {p : ℝ × Space} (hp : p ∈ region S) (i : Fin 3) (θ : Sphere) :
    coord D p i (D.N p θ) = -(D.b p θ *
      diff (Time.Domain.closedInterval D.pos) (D.phase.phase θ) p ((0:ℝ),D.frame.E i p)) := by
  have hb := (D.phase.b_pos hp.1 (mem_univ θ)).ne'
  have hL : (D.phase.L p θ).2 = D.N p θ := zero_add _
  rw [du_pair D.phase hp.1 (mem_univ θ),metric_slice,hL]
  change D.slab.slice p (D.N p θ) (D.frame.E i p) = _
  rw [mul_zero,zero_add]
  field_simp

theorem normal_measurable (i : Fin 3) :
    Measurable fun z : ↥(region S) × Sphere => coord D z.1 i (D.N z.1 z.2) := by
  have h1 := (du_joint D.phase).measurable
  have h2 : Measurable fun z : ↥(region S) × Sphere => ((0:ℝ),D.frame.E i z.1) :=
    measurable_const.prodMk ((frame_measurable D i).comp measurable_fst)
  have h3 : Continuous fun z : ((ℝ × Space) →L[ℝ] ℝ) × (ℝ × Space) => z.1 z.2 := by fun_prop
  have h4 := ((lapse_measurable D).mul (h3.measurable.comp (h1.prodMk h2))).neg
  exact (congrArg Measurable (funext fun z : ↥(region S) × Sphere =>
    coord_normal D z.1.2 i z.2)).mpr h4

theorem jacobian_measurable (i : Fin 3) : Measurable fun z : ↥(region S) × Sphere =>
    coord D z.1 i (D.J D.ν z.1 ((z.2:Space) - D.ν)) := by
  have h1 : Continuous fun z : (Space →L[ℝ] Space →L[ℝ] ℝ) × (Space →L[ℝ] Space) × Space × Space =>
      z.1 (z.2.1 z.2.2.1) z.2.2.2 := by fun_prop
  have h2 : Measurable fun z : ↥(region S) × Sphere => D.slab.slice z.1 :=
    (metric_measurable D).comp measurable_fst
  have h3 : Measurable fun z : ↥(region S) × Sphere => D.J D.ν z.1 :=
    (D.J_borel D.ν).comp measurable_fst
  have h4 : Measurable fun z : ↥(region S) × Sphere => (z.2:Space) - D.ν :=
    (measurable_subtype_coe.comp measurable_snd).sub measurable_const
  have h5 : Measurable fun z : ↥(region S) × Sphere => D.frame.E i z.1 :=
    (frame_measurable D i).comp measurable_fst
  exact h1.measurable.comp (h2.prodMk (h3.prodMk (h4.prodMk h5)))

/-- The value at the centre of a jointly measurable function. -/
theorem centre_measurable {Y : Type*} [MeasurableSpace Y] {f : ℝ × Space → Sphere → Y}
    (hf : Measurable fun z : ↥(region S) × Sphere => f z.1 z.2) (ν : Sphere) :
    Measurable fun z : ↥(region S) × Sphere => f z.1 ν :=
  hf.comp (g := fun z : ↥(region S) × Sphere => f z.1 z.2)
    (f := fun z : ↥(region S) × Sphere => (z.1,ν)) (measurable_fst.prodMk measurable_const)

theorem w_measurable : Measurable fun z : ↥(region S) × Sphere =>
    D.components z.1 (D.w z.1 z.2) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i => ?_)
  have h1 := ((normal_measurable D i).sub (centre_measurable
    (f := fun p θ => coord D p i (D.N p θ)) (normal_measurable D i) D.ν)).const_mul √(2^D.j)
  refine (congrArg Measurable (funext fun z : ↥(region S) × Sphere => ?_)).mpr h1
  change coord D z.1 i (√(2^D.j) • (D.N z.1 z.2 - D.N z.1 D.ν)) = _
  rw [map_smul,map_sub,smul_eq_mul]
  rfl

/-- The points of the inner region form a Borel set. -/
theorem inner_measurable (r : ℝ) : MeasurableSet {z : ↥(region S) × Sphere | ‖z.1.val.2‖ ≤ r} :=
  measurableSet_le ((measurable_snd.comp (measurable_subtype_coe.comp measurable_fst)).norm)
    measurable_const

theorem slopes_measurable : Measurable fun z : ↥(region S) × Sphere =>
    D.components z.1 (slopes D z.1 z.2) := by
  have h2 : Measurable fun z : ↥(region S) × Sphere =>
      D.components z.1 (√(2^D.j) • D.J D.ν z.1 ((z.2:Space) - D.ν)) := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i => ?_)
    refine (congrArg Measurable (funext fun z : ↥(region S) × Sphere => ?_)).mpr
      ((jacobian_measurable D i).const_mul √(2^D.j))
    exact (coord D z.1 i).map_smul _ _
  have h3 : Measurable fun z : ↥(region S) × Sphere => if ‖z.1.val.2‖ ≤ 2*q.R then
      D.components z.1 (√(2^D.j) • D.J D.ν z.1 ((z.2:Space) - D.ν)) else
        D.components z.1 (D.w z.1 z.2) :=
    Measurable.ite (inner_measurable (2*q.R)) h2 (w_measurable D)
  refine (congrArg Measurable (funext fun z : ↥(region S) × Sphere => ?_)).mpr h3
  by_cases h : ‖z.1.val.2‖ ≤ 2*q.R
  · rw [slopes,if_pos h]
    exact (if_pos h).symm
  · rw [slopes,if_neg h]
    exact (if_neg h).symm

/-- Tensor powers of a bounded vector with a bounded symbol are amplitudes. -/
theorem power_amplitude {v : ℝ × Space → Sphere → Space} {G : ℝ × Space → Sphere → ℂ} {R C : ℝ}
    (hv : Measurable fun z : ↥(region S) × Sphere => v z.1 z.2)
    (hG : Measurable fun z : ↥(region S) × Sphere => G z.1 z.2)
    (hR : ∀ p ∈ region S, ∀ θ ∈ D.cap, ‖v p θ‖ ≤ R)
    (hC : ∀ p ∈ region S, ∀ θ ∈ D.cap, ‖G p θ‖ ≤ C) (k : ℕ) :
    D.Amplitude fun p θ => power k (v p θ) (G p θ) where
  borel := by
    have h1 : Measurable fun z : ↥(region S) × D.cap => (v z.1 z.2,G z.1 z.2) :=
      (hv.prodMk hG).comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
    exact (power_continuous (W := ℂ) k).comp_stronglyMeasurable h1.stronglyMeasurable
  bounded p hp := ⟨R^k*C,fun θ hθ => by
    rw [power_norm]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hR p hp θ hθ) k) (hC p hp θ hθ)
      (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans (hR p hp θ hθ)) k)⟩

end Borel

/-! ### Sums of amplitudes -/

theorem op_add_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [MeasurableSpace V] [BorelSpace V] {G G' Z : ℝ × Space → Sphere → V} (hG : D.Amplitude G)
    (hG' : D.Amplitude G') (g : D.Data) (ht : t ∈ Icc 0 S)
    (h : ∀ p ∈ region S, ∀ θ ∈ D.cap, Z p θ = G p θ + G' p θ) :
    D.sliceNorm t (fun p => ‖D.op Z g p‖ₑ) ≤
      D.sliceNorm t (fun p => ‖D.op G g p‖ₑ) + D.sliceNorm t (fun p => ‖D.op G' g p‖ₑ) := by
  letI := FiniteDimensional.complete ℂ V
  letI := FiniteDimensional.proper ℂ V
  have h1 (x : Space) : D.op Z g (t,x) = D.op G g (t,x) + D.op G' g (t,x) :=
    op_combination D hG hG' g (p := (t,x)) ⟨ht,mem_univ x⟩ (.id ℂ V) (.id ℂ V) fun θ hθ =>
      h (t,x) ⟨ht,mem_univ x⟩ θ hθ
  have h2 := (slice_measurable D hG g ht).aestronglyMeasurable
    (μ := PhaseSlab.sliceVolume D.slab t)
  have h3 := (slice_measurable D hG' g ht).aestronglyMeasurable
    (μ := PhaseSlab.sliceVolume D.slab t)
  calc D.sliceNorm t (fun p => ‖D.op Z g p‖ₑ) =
        eLpNorm (fun x => D.op Z g (t,x)) 2 (PhaseSlab.sliceVolume D.slab t) := eLpNorm_enorm _
    _ = eLpNorm ((fun x => D.op G g (t,x)) + fun x => D.op G' g (t,x)) 2
        (PhaseSlab.sliceVolume D.slab t) := congrArg (fun f => eLpNorm f 2 _) (funext h1)
    _ ≤ _ := eLpNorm_add_le h2 h3 one_le_two
    _ = _ := congrArg₂ (· + ·) (eLpNorm_enorm _).symm (eLpNorm_enorm _).symm

/-! ### Comparison symbols -/

/-- A symbol G with the size `KE` on the cap and a comparison `G₀`, which differs from G by `KEδ` in
the section norm and has the order K and the size `KE` in the disk of radius `2δ`. -/
structure Comparison (K E : ℝ) (G G₀ : ℝ × Space → Sphere → ℝ) : Prop where
  order : jetConst ≤ K
  size : 0 ≤ E
  borel : Measurable fun z : ↥(region S) × Sphere => G z.1 z.2
  borel₀ : Measurable fun z : ↥(region S) × Sphere => G₀ z.1 z.2
  bound : ∀ p ∈ region S, ∀ θ ∈ D.cap, |G p θ| ≤ K*E
  error : D.sectionNorm (fun p θ => ‖G p θ - G₀ p θ‖ₑ) ≤ ENNReal.ofReal (K*E*D.δ)
  jet : ∀ p ∈ region S, ∀ b : Frame D.ν,
    Nonempty (DiskJet K (K*E) fun z => ((G₀ p (chart b ((2*D.δ) • z)) : ℝ) : ℂ))

variable {D} {K E : ℝ} {G G₀ : ℝ × Space → Sphere → ℝ}

theorem Comparison.bound₀ (C : Comparison D K E G G₀) {p : ℝ × Space} (hp : p ∈ region S)
    {θ : Sphere} (hθ : θ ∈ D.cap) : |G₀ p θ| ≤ K*E := by
  obtain ⟨d⟩ := C.jet p hp (Initial.CapArea.frame D.ν)
  obtain ⟨h1,h2⟩ := cap_point D (Initial.CapArea.frame D.ν) hθ
  have h3 := d.value.2 _ (mem_closedBall_zero_iff.mpr (h1.trans (by norm_num)))
  beta_reduce at h3
  rwa [h2,Complex.norm_real] at h3

theorem one_add_le_pow (k : ℕ) : (k:ℝ) + 1 ≤ 2*√3^k := by
  have h1 : (17:ℝ)/10 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 := one_add_mul_le_pow (a := √3 - 1) (by linarith) k
  rw [add_sub_cancel] at h2
  nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- Step 2: the estimate of the comparison amplitude. -/
theorem Comparison.main_slice (C : Comparison D K E G G₀) (k : ℕ) (g : D.Data)
    (ht : t ∈ Icc 0 S) : D.sliceNorm t (fun p => ‖D.op (fun p θ =>
      power k (D.components p (slopes D p θ)) ((G₀ p θ : ℝ) : ℂ)) g p‖ₑ) ≤
        ENNReal.ofReal (2*scalarConst q*K^3 * (E * (6*q.H*D.cs)^k * (1+k))) * ‖g‖ₑ := by
  have hH := FixedInput.H_pos q
  have hc := D.cs_mem.1
  have hK : 1 ≤ K := one_le_jetConst.trans C.order
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hE := C.size
  have hs := zero_le_one.trans (one_le_scalarConst q)
  let A : ℝ := ((k+1)*K)^2 * ((2*(q.H*D.cs))^k * (K*E))
  have hA : 0 ≤ A := by positivity
  have hv := slopes_measurable D
  have hC : Measurable fun z : ↥(region S) × Sphere => ((G₀ z.1 z.2 : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp C.borel₀
  have hG : D.Amplitude fun p θ =>
      power k (D.components p (slopes D p θ)) ((G₀ p θ : ℝ) : ℂ) :=
    power_amplitude D hv hC (fun p hp θ hθ => (slope_cap D hp hθ).2) (C := K*E)
      (fun p hp θ hθ => by rw [Complex.norm_real]; exact C.bound₀ hp hθ) k
  have h1 := array_slice D hG g ht (B := ENNReal.ofReal (scalarConst q * A) * ‖g‖ₑ) fun I => by
    refine scalar_bound D (Initial.CapArea.frame D.ν) hA ?_ (fun p hp => ?_) g ht
    · have h2 (j : Fin k) : Measurable fun z : ↥(region S) × Sphere =>
          D.components z.1 (slopes D z.1 z.2) (I j) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (I j)).continuous.measurable.comp hv
      exact (Complex.measurable_ofReal.comp
        (Finset.measurable_prod _ fun j _ => h2 j)).smul hC
    · obtain ⟨d⟩ := C.jet p hp (Initial.CapArea.frame D.ν)
      obtain ⟨d'⟩ := DiskJet.prod k (fun j z => ((D.components p (slopes D p
        (chart (Initial.CapArea.frame D.ν) ((2*D.δ) • z))) (I j) : ℝ) : ℂ))
          fun j => slope_jet D _ hp (I j)
      have h3 : k*jetConst + K ≤ (k+1)*K := by
        nlinarith [C.order,(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      have h4 : 0 ≤ k*jetConst + K :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg k) (zero_le_one.trans one_le_jetConst)) hK0
      have h5 : 1 ≤ (k+1)*K := by nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      refine ⟨(((d'.mul d).raise h4 h3).congr (funext fun z => ?_)).toBounds h5⟩
      rw [power_apply,Complex.ofReal_prod]
      rfl
  refine h1.trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h2 : √((Fintype.card (Fin k → Fin 3) : ℕ) : ℝ) = √3^k := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    have h3 : (3:ℝ)^k = (√3^k)^2 := by
      rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]
    rw [h3,Real.sqrt_sq (by positivity)]
  have h3 : (√3:ℝ)^k * √3^k = 3^k := by
    rw [← mul_pow,Real.mul_self_sqrt (by norm_num)]
  have h4 := one_add_le_pow k
  have h5 : (6*q.H*D.cs)^k = 3^k * (2*(q.H*D.cs))^k := by
    rw [← mul_pow]
    congr 1
    ring
  have h6 : (0:ℝ) ≤ √3^k * (k+1) := by positivity
  rw [h2,h5]
  calc √3^k * (scalarConst q * A) =
        scalarConst q * K^3 * E * (2*(q.H*D.cs))^k * ((√3^k * (k+1)) * (k+1)) := by
        simp only [A]
        ring
    _ ≤ scalarConst q * K^3 * E * (2*(q.H*D.cs))^k * ((√3^k * (k+1)) * (2*√3^k)) := by
        gcongr
    _ = scalarConst q * K^3 * E * (2*(q.H*D.cs))^k * (2 * (√3^k * √3^k) * (k+1)) := by ring
    _ = _ := by
        rw [h3]
        ring

/-- The constant of the estimate for symbols with a comparison of the size K. -/
def tensorConst (q : FixedChoices) (K : ℝ) : ℝ := 2*scalarConst q*K^3 + coareaConst*K

/-- The tensor powers of a symbol with a comparison are bounded on every slice. -/
theorem Comparison.tensor_slice (C : Comparison D K E G G₀) (k : ℕ) (g : D.Data)
    (ht : t ∈ Icc 0 S) :
    D.sliceNorm t (fun p => ‖D.op (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) g p‖ₑ) ≤
      ENNReal.ofReal (tensorConst q K * (E * (6*q.H*D.cs)^k * (1+k))) * ‖g‖ₑ := by
  have hH := FixedInput.H_pos q
  have hc := D.cs_mem.1
  have hc1 : D.cs ≤ 1 := D.cs_le.1.trans (by norm_num)
  have hK0 : 0 ≤ K := zero_le_one.trans (one_le_jetConst.trans C.order)
  have hE := C.size
  have hδ := δ_pos D
  have hη := D.η_mem
  have hco := coareaConst_pos.le
  let R : ℝ := q.H*D.cs
  have hR : 0 ≤ R := by positivity
  let v (p : ℝ × Space) (θ : Sphere) : Space := D.components p (D.w p θ)
  let v' (p : ℝ × Space) (θ : Sphere) : Space := D.components p (slopes D p θ)
  have hv := w_measurable D
  have hv' := slopes_measurable D
  have cG : Measurable fun z : ↥(region S) × Sphere => ((G z.1 z.2 - G₀ z.1 z.2 : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (C.borel.sub C.borel₀)
  have cG₀ : Measurable fun z : ↥(region S) × Sphere => ((G₀ z.1 z.2 : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp C.borel₀
  have b₀ : ∀ p ∈ region S, ∀ θ ∈ D.cap, ‖((G₀ p θ : ℝ) : ℂ)‖ ≤ K*E := fun p hp θ hθ => by
    rw [Complex.norm_real]
    exact C.bound₀ hp hθ
  have b₁ : ∀ p ∈ region S, ∀ θ ∈ D.cap, ‖((G p θ - G₀ p θ : ℝ) : ℂ)‖ ≤ K*E + K*E :=
    fun p hp θ hθ => by
      rw [Complex.norm_real]
      exact (_root_.norm_sub_le _ _).trans (add_le_add (C.bound p hp θ hθ) (C.bound₀ hp hθ))
  have a₁ : D.Amplitude fun p θ => power k (v p θ) ((G p θ - G₀ p θ : ℝ) : ℂ) :=
    power_amplitude D hv cG (fun p hp θ hθ => (slope_cap D hp hθ).1) b₁ k
  have a₂ : D.Amplitude fun p θ => power k (v p θ) ((G₀ p θ : ℝ) : ℂ) :=
    power_amplitude D hv cG₀ (fun p hp θ hθ => (slope_cap D hp hθ).1) b₀ k
  have a₃ : D.Amplitude fun p θ => power k (v' p θ) ((G₀ p θ : ℝ) : ℂ) :=
    power_amplitude D hv' cG₀ (fun p hp θ hθ => (slope_cap D hp hθ).2) b₀ k
  have a₄ : D.Amplitude fun p θ => power k (v p θ) ((G₀ p θ : ℝ) : ℂ) -
      power k (v' p θ) ((G₀ p θ : ℝ) : ℂ) := by
    refine (congrArg D.Amplitude (funext fun p => funext fun θ => ?_)).mpr
      (amplitude_add D a₂ (amplitude_map D a₃ (-ContinuousLinearMap.id ℂ _)))
    exact sub_eq_add_neg _ _
  have s₁ := op_add_slice D (Z := D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) a₁ a₂ g ht
    fun p _ θ _ => by
      rw [← power_add,← Complex.ofReal_add,sub_add_cancel]
      rfl
  have s₂ := op_add_slice D (Z := fun p θ => power k (v p θ) ((G₀ p θ : ℝ) : ℂ)) a₄ a₃ g ht
    fun p _ θ _ => (sub_add_cancel _ _).symm
  -- the change of the symbol
  have e₁ : D.sectionNorm (fun p θ => ‖power k (v p θ) ((G p θ - G₀ p θ : ℝ) : ℂ)‖ₑ) ≤
      ENNReal.ofReal (R^k * (K*E*D.δ)) := by
    refine (sectionNorm_multiple D (c := ENNReal.ofReal (R^k)) ENNReal.ofReal_ne_top
      (F' := fun p θ => ‖G p θ - G₀ p θ‖ₑ) fun p hp θ hθ => ?_).trans ?_
    · rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (by positivity),power_norm,
        Complex.norm_real]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact pow_le_pow_left₀ (norm_nonneg _) (slope_cap D hp hθ).1 k
    · rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right C.error _
  -- the change of the slots
  have e₂ : D.sectionNorm (fun p θ => ‖power k (v p θ) ((G₀ p θ : ℝ) : ℂ) -
      power k (v' p θ) ((G₀ p θ : ℝ) : ℂ)‖ₑ) ≤ ENNReal.ofReal (k * R^k * (K*E*D.δ)) := by
    refine (sectionNorm_multiple D (c := ENNReal.ofReal (k * R^(k-1) * (K*E)))
      ENNReal.ofReal_ne_top (F' := fun p θ => ‖v p θ - v' p θ‖ₑ) fun p hp θ hθ => ?_).trans ?_
    · rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((power_difference (slope_cap D hp hθ).1
        (slope_cap D hp hθ).2 _ k).trans ?_)
      rw [mul_assoc _ (K*E),mul_comm (K*E)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left (b₀ p hp θ hθ) (norm_nonneg _)
    · refine (mul_le_mul_right (slope_error D) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (k:ℝ) * R^(k-1) * R = k * R^k := by
        rcases k with _ | k
        · simp
        · rw [Nat.add_sub_cancel,mul_assoc,← pow_succ]
      calc k * R^(k-1) * (K*E) * (q.H*η*(D.cs*D.δ)) = (k * R^(k-1) * R) * (K*E*D.δ) * η := by
            simp only [R]
            ring
        _ ≤ (k * R^(k-1) * R) * (K*E*D.δ) * 1 :=
            mul_le_mul_of_nonneg_left hη.2 (by positivity)
        _ = _ := by rw [h1,mul_one]
  have hw : coareaConst * 2^D.j * D.δ * D.δ ≤ coareaConst := by
    have h1 : (2:ℝ)^D.j * D.δ^2 = D.cs^2 := by
      rw [← scale_width D,mul_pow,Real.sq_sqrt (by positivity)]
    calc coareaConst * 2^D.j * D.δ * D.δ = coareaConst * (2^D.j * D.δ^2) := by ring
      _ ≤ coareaConst * 1 := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left (pow_le_one₀ hc.le hc1) hco
      _ = _ := mul_one _
  have hRk : R^k ≤ (6*q.H*D.cs)^k := by
    refine pow_le_pow_left₀ hR ?_ k
    have : 0 ≤ q.H*D.cs := hR
    simp only [R]
    nlinarith
  have f₁ := (slice_bound D a₁ g ht).trans
    (mul_le_mul_left (mul_le_mul_right e₁ _) _)
  have f₂ := (slice_bound D a₄ g ht).trans
    (mul_le_mul_left (mul_le_mul_right e₂ _) _)
  have f₃ := C.main_slice k g ht
  rw [← ENNReal.ofReal_mul (by positivity)] at f₁ f₂
  refine (s₁.trans (add_le_add f₁ (s₂.trans (add_le_add f₂ f₃)))).trans ?_
  have hs := zero_le_one.trans (one_le_scalarConst q)
  rw [← add_mul,← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h7 : 0 ≤ R^k * (K*E) * (1+k) := by positivity
  calc coareaConst * 2^D.j * D.δ * (R^k * (K*E*D.δ)) +
        (coareaConst * 2^D.j * D.δ * (k * R^k * (K*E*D.δ)) +
          2*scalarConst q*K^3 * (E * (6*q.H*D.cs)^k * (1+k))) =
        (coareaConst * 2^D.j * D.δ * D.δ) * (R^k * (K*E) * (1+k)) +
          2*scalarConst q*K^3 * (E * (6*q.H*D.cs)^k * (1+k)) := by ring
    _ ≤ coareaConst * ((6*q.H*D.cs)^k * (K*E) * (1+k)) +
          2*scalarConst q*K^3 * (E * (6*q.H*D.cs)^k * (1+k)) := by
        refine add_le_add ((mul_le_mul_of_nonneg_right hw h7).trans
          (mul_le_mul_of_nonneg_left ?_ hco)) le_rfl
        gcongr
    _ = _ := by
        rw [tensorConst]
        ring

end Curvature.Optical.CapProducts
