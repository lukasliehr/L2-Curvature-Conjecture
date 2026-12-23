import Curvature.Optical.SignedFaces.NormalTrace
import Curvature.Sequence.Holder

/-!
# Observer derivatives of the null generator and the normal on a signed face

`st:fd149-2:null-derivatives`. In an orthonormal screen frame `D_{E_A}L = ∑ χ_{AC} E_C - κ_A L` and
`D_L L = -d L`, so `|DL|² = |χ|² + 2|κ|² + 2d²` in the observer metric. The array of the derivatives
of `T` is `(a,0,0)` minus the rows of `k`, hence `|DT| ≤ |a| + |k|`. These identities hold on the
closed slab. Section bounds in `L²` and `L⁴` give the cubic bound on the face by Hölder's inequality
on the sections.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped Curvature.NormalFoliation ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical

open Angular (Space Sphere)
open ClosedData (times)
open Lapse (UniformProduct)
open NormalData (Event)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock)
open Strategy (Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model
local notation "A₀" => 𝓘(ℝ,Event)

variable {S Λ : ℝ}

private theorem length_add {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    √(∑ i, (a i + b i) ^ 2) ≤ √(∑ i, a i ^ 2) + √(∑ i, b i ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  simpa [EuclideanSpace.norm_eq] using h

namespace Lapse.UniformProduct

variable (D : UniformProduct S Λ)

/-- The open slab is dense in the closed one. -/
theorem inner_dense : DenseRange D.inner := by
  intro p
  let g : ℝ → D.times × Space := fun r => (projIcc 0 S D.length.le r,p.2)
  have hg : Continuous g := continuous_projIcc.prodMk continuous_const
  have hp : g p.1.val = p := Prod.ext (projIcc_of_mem D.length.le p.1.property) rfl
  have ht : p.1.val ∈ closure (Ioo 0 S) := by
    rw [closure_Ioo D.length.ne]
    exact p.1.property
  rw [← hp]
  refine closure_mono ?_ (image_closure_subset_closure_image hg (mem_image_of_mem g ht))
  rintro _ ⟨r,hr,rfl⟩
  exact ⟨(⟨r,hr⟩,p.2),Prod.ext (projIcc_of_mem D.length.le (Ioo_subset_Icc_self hr)).symm rfl⟩

/-- A smooth field which vanishes on the open slab vanishes. -/
theorem field_unique {Y : ∀ p : D.times × Space, TangentSpace A p} (hY : SmoothField A Y)
    (h : ∀ q, Y (D.inner q) = 0) (p : D.times × Space) : Y p = 0 := by
  have hc (i : Fin 4) : D.field p (Y p) (D.setting.e i p) = 0 := by
    have hs := (Coarea.scalar_contMDiff (D.smooth_field hY (D.setting.smooth i))).continuous
    refine congrFun (hs.ext_on D.inner_dense continuous_const ?_) p
    rintro _ ⟨q,rfl⟩
    change D.field (D.inner q) (Y (D.inner q)) _ = 0
    rw [h q,map_zero]
    rfl
  have hd := D.setting.decompose p (Y p)
  rw [hd]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hc i,mul_zero,zero_smul]

variable (p : D.times × Space)

theorem unit_self : D.field p (D.unit p) (D.unit p) = -1 := normal_unit (D.setting.timelike p)

theorem nabla_unit_unit (x : TangentSpace A p) :
    D.field p (D.nabla D.unit p x) (D.unit p) = 0 := by
  have h := D.setting.metric.toSmoothMetric.pair_deriv D.smooth_unit D.smooth_unit p x
  have he : (fun q => D.field q (D.unit q) (D.unit q)) = fun _ => (-1:ℝ) := funext D.unit_self
  rw [he,mvfderiv_const,D.setting.metric.symm p (D.unit p)] at h
  have h' : (0:ℝ) = D.field p (D.nabla D.unit p x) (D.unit p) +
      D.field p (D.nabla D.unit p x) (D.unit p) := h
  linarith

/-- The derivative of `T` has the rows of `-k` as its spatial components. -/
theorem observer_unit (x : TangentSpace A p) : D.observer p (D.nabla D.unit p x) =
    ∑ i : Fin 3, D.second p x (D.setting.e i.succ p) ^ 2 := by
  rw [D.observer_sum,Fin.sum_univ_succ,D.setting.e_zero]
  have h : D.field p (D.nabla D.unit p x) (normal A D.field (cutClock D.times) p) = 0 :=
    D.nabla_unit_unit p x
  rw [h]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add]
  exact Finset.sum_congr rfl fun i _ => (neg_sq _).symm

theorem accel_observer : √(D.observer p (D.nabla D.unit p (D.unit p))) = D.accelSize p := by
  rw [D.observer_unit]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => neg_sq _)

end Lapse.UniformProduct

namespace SignedFaces

variable {D : UniformProduct S Λ} {W : SignedFaces D} {σ : Sign} {θ : Sphere}
  {p : D.times × Space} {f : Fin 2 → TangentSpace A p}

/-- The observer length in the frame `(T,V,E₁,E₂)`. -/
theorem observer_frame (hf : W.Frame σ θ p f) (x : TangentSpace A p) :
    D.observer p x = D.field p x (D.unit p) ^ 2 +
      (D.field p x (W.V σ θ p) ^ 2 + ∑ a, D.field p x (f a) ^ 2) := by
  have h := slice_trace hf (LinearMap.BilinForm.linMulLin (D.field p x).toLinearMap
    (D.field p x).toLinearMap)
  simp only [LinearMap.BilinForm.linMulLin_apply,← pow_two] at h
  rw [D.observer_sum,Fin.sum_univ_succ,D.setting.e_zero]
  exact congrArg _ h

variable (W σ θ p)

theorem unit_V : D.field p (D.unit p) (W.V σ θ p) = 0 :=
  (Dispersive.time_perp_iff D.temporal p _).mpr ((W.U_phase σ).N_tangent D.temporal p θ)

theorem V_self : D.field p (W.V σ θ p) (W.V σ θ p) = 1 := (W.U_phase σ).N_unit p θ

theorem L_unit : D.field p (W.L σ θ p) (D.unit p) = -1 := by
  rw [L,map_add,add_apply,D.unit_self,D.setting.metric.symm p (W.V σ θ p)]
  exact (congrArg (-1 + ·) (W.unit_V σ θ p)).trans (add_zero _)

theorem L_V : D.field p (W.L σ θ p) (W.V σ θ p) = 1 := by
  rw [L,map_add,add_apply,W.unit_V,W.V_self,zero_add]

theorem L_self : D.field p (W.L σ θ p) (W.L σ θ p) = 0 := by
  have h : D.field p (W.L σ θ p) (D.unit p + W.V σ θ p) = 0 := by
    rw [map_add,W.L_unit,W.L_V]
    norm_num
  exact h

theorem observer_L : D.observer p (W.L σ θ p) = 2 := by
  rw [Lapse.UniformProduct.observer,W.L_self,D.setting.metric.symm p (D.unit p)]
  have h := W.L_unit σ θ p
  change 0 + 2 * D.field p (W.L σ θ p) (D.unit p) ^ 2 = 2
  rw [h]
  norm_num

/-- The derivative of the generator is orthogonal to the generator. -/
theorem nabla_L_L (x : TangentSpace A p) :
    D.field p (D.nabla (W.L σ θ) p x) (W.L σ θ p) = 0 := by
  have h := D.setting.metric.toSmoothMetric.pair_deriv (W.smooth_L σ θ) (W.smooth_L σ θ) p x
  have he : (fun q => D.field q (W.L σ θ q) (W.L σ θ q)) = fun _ => (0:ℝ) :=
    funext (W.L_self σ θ)
  rw [he,mvfderiv_const,D.setting.metric.symm p (W.L σ θ p)] at h
  have h' : (0:ℝ) = D.field p (D.nabla (W.L σ θ) p x) (W.L σ θ p) +
      D.field p (D.nabla (W.L σ θ) p x) (W.L σ θ p) := h
  linarith

theorem nabla_L_unit (x : TangentSpace A p) :
    D.field p (D.nabla (W.L σ θ) p x) (D.unit p) = D.second p x (W.V σ θ p) := by
  have h := D.setting.metric.toSmoothMetric.pair_deriv (W.smooth_L σ θ) D.smooth_unit p x
  have he : (fun q => D.field q (W.L σ θ q) (D.unit q)) = fun _ => (-1:ℝ) :=
    funext (W.L_unit σ θ)
  rw [he,mvfderiv_const,D.setting.metric.symm p (W.L σ θ p)] at h
  have h' : (0:ℝ) = D.field p (D.nabla (W.L σ θ) p x) (D.unit p) +
      D.field p (D.nabla D.unit p x) (D.unit p + W.V σ θ p) := h
  rw [map_add,D.nabla_unit_unit,zero_add] at h'
  change _ = -(D.field p (D.nabla D.unit p x) (W.V σ θ p))
  linarith

theorem nabla_L_V (x : TangentSpace A p) :
    D.field p (D.nabla (W.L σ θ) p x) (W.V σ θ p) = -D.second p x (W.V σ θ p) := by
  have h : D.field p (D.nabla (W.L σ θ) p x) (D.unit p + W.V σ θ p) = 0 := W.nabla_L_L σ θ p x
  rw [map_add,W.nabla_L_unit] at h
  linarith

/-- `D_L L = -d L` on the closed slab. -/
theorem generator_self : D.nabla (W.L σ θ) p (W.L σ θ p) = (-W.d σ θ p) • W.L σ θ p := by
  have hs : SmoothField A fun p => D.nabla (W.L σ θ) p (W.L σ θ p) + W.d σ θ p • W.L σ θ p :=
    Coarea.smooth_add_field (D.smooth_nabla (W.smooth_L σ θ) (W.smooth_L σ θ))
      (Coarea.smooth_smul_field (W.smooth_d σ θ) (W.smooth_L σ θ))
  have h := D.field_unique hs (fun q => by
    have hL := congrArg (D.push q) ((W.optical σ θ).L_derivative_L (mem_univ q))
    have hd := D.push_nabla q (W.smooth_L σ θ) (W.inner_L σ θ) ((W.optical σ θ).L q)
    rw [map_smul,W.inner_L,W.inner_d] at hL
    rw [W.inner_L] at hd
    rw [← hd]
    exact (congrArg (· + W.d σ θ (D.inner q) • W.L σ θ (D.inner q)) hL).trans
      (by rw [neg_smul,neg_add_cancel])) p
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h

variable {W σ θ p}

/-- One screen row of the derivative of the generator. -/
theorem observer_row (hf : W.Frame σ θ p f) (a : Fin 2) :
    D.observer p (D.nabla (W.L σ θ) p (f a)) =
      2 * W.kappa σ θ p (f a) ^ 2 + ∑ c, W.chi σ θ p (f a) (f c) ^ 2 := by
  have hk : D.second p (f a) (W.V σ θ p) = W.kappa σ θ p (f a) :=
    D.second_symm (hf.time a) ((W.U_phase σ).N_tangent D.temporal p θ)
  rw [observer_frame hf,W.nabla_L_unit,W.nabla_L_V,hk]
  change _ + (_ + ∑ c, W.chi σ θ p (f a) (f c) ^ 2) = _
  ring

variable (W σ θ p)

/-- `|DL|² = |χ|² + 2|κ|² + 2d²`. -/
theorem generator_size : W.derivativeSize σ θ (W.L σ θ) p ^ 2 =
    W.size₂ σ θ p (W.chi σ θ p) ^ 2 + 2 * W.size₁ σ θ p (W.kappa σ θ p) ^ 2 +
      2 * W.d σ θ p ^ 2 := by
  obtain ⟨f,hf⟩ := W.exists_frame σ θ p
  have h₀ : D.observer p (D.nabla (W.L σ θ) p (W.L σ θ p)) = 2 * W.d σ θ p ^ 2 := by
    rw [W.generator_self,D.observer_sum]
    simp only [map_smul,smul_apply,smul_eq_mul,mul_pow,neg_sq]
    rw [← Finset.mul_sum,← D.observer_sum,W.observer_L]
    ring
  rw [W.derivativeSize_frame σ θ _ hf,h₀,size₁_frame hf,size₂_frame hf,
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    Finset.sum_congr rfl fun a _ => observer_row hf a,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

/-- `|DT| ≤ |a| + |k|`. -/
theorem unit_size : W.derivativeSize σ θ D.unit p ≤ D.accelSize p + D.secondSize p := by
  obtain ⟨f,hf⟩ := W.exists_frame σ θ p
  let F : Fin 3 → TangentSpace A p := Fin.cons (W.V σ θ p) f
  let a (x : Fin 3 × Fin 3) : ℝ := if x.1 = 0 then D.second p (D.unit p) (D.setting.e x.2.succ p)
    else 0
  let b (x : Fin 3 × Fin 3) : ℝ := D.second p (F x.1) (D.setting.e x.2.succ p)
  have ha : √(∑ x, a x ^ 2) = D.accelSize p := by
    rw [← D.accel_observer,D.observer_unit,Fintype.sum_prod_type,Fin.sum_univ_succ]
    refine congrArg Real.sqrt ((congrArg _ (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero _))
    exact Finset.sum_eq_zero fun j _ => by
      change (if i.succ = 0 then _ else (0:ℝ)) ^ 2 = 0
      rw [if_neg (Fin.succ_ne_zero i),zero_pow two_ne_zero]
  have hb : √(∑ x, b x ^ 2) = D.secondSize p := by
    refine congrArg Real.sqrt ?_
    calc ∑ x, b x ^ 2 = ∑ j : Fin 3, ∑ i : Fin 3, D.second p (F i) (D.setting.e j.succ p) ^ 2 := by
          rw [Fintype.sum_prod_type_right]
      _ = ∑ j : Fin 3, ∑ i : Fin 3,
            D.second p (D.setting.e i.succ p) (D.setting.e j.succ p) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          let ℓ : TangentSpace A p →ₗ[ℝ] ℝ :=
            { toFun := fun x => D.second p x (D.setting.e j.succ p)
              map_add' := fun x y => by rw [map_add,add_apply]
              map_smul' := fun c x => by rw [map_smul,smul_apply]; rfl }
          have h := slice_trace hf (LinearMap.BilinForm.linMulLin ℓ ℓ)
          simp only [LinearMap.BilinForm.linMulLin_apply,← pow_two] at h
          rw [Fin.sum_univ_succ (f := fun i => D.second p (F i) (D.setting.e j.succ p) ^ 2)]
          exact h.symm
      _ = _ := Finset.sum_comm
  have h : W.derivativeSize σ θ D.unit p = √(∑ x, (a x + b x) ^ 2) := by
    have h₀ := W.derivativeSize_frame σ θ D.unit hf
    have hl : D.nabla D.unit p (W.L σ θ p) = D.nabla D.unit p (D.unit p + W.V σ θ p) := rfl
    have he : ∑ x, (a x + b x) ^ 2 = D.observer p (D.nabla D.unit p (W.L σ θ p)) +
        ∑ i, D.observer p (D.nabla D.unit p (f i)) := by
      rw [Fintype.sum_prod_type,Fin.sum_univ_succ,hl,D.observer_unit]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
        (Finset.sum_congr rfl fun i _ => ?_)
      · rw [map_add,add_apply]
        rfl
      · rw [D.observer_unit]
        refine Finset.sum_congr rfl fun j _ => ?_
        change ((if i.succ = 0 then _ else (0:ℝ)) + _) ^ 2 = _
        rw [if_neg (Fin.succ_ne_zero i),zero_add]
        rfl
    rw [he,← h₀]
    exact (Real.sqrt_sq (Real.sqrt_nonneg _ : 0 ≤ W.derivativeSize σ θ D.unit p)).symm
  rw [h,← ha,← hb]
  exact length_add a b

/-- The sum `|χ| + |κ| + |d| + |k| + |a|`. -/
def observerSum (p : D.times × Space) : ℝ := ∑ i : Fin 5, W.sectionSize σ θ (Fin.natAdd 3 i) p

theorem observerSum_eq : W.observerSum σ θ p = W.size₂ σ θ p (W.chi σ θ p) +
    W.size₁ σ θ p (W.kappa σ θ p) + |W.d σ θ p| + D.secondSize p + D.accelSize p :=
  Fin.sum_univ_five _

theorem generator_le : W.derivativeSize σ θ (W.L σ θ) p ≤ √2 * (W.size₂ σ θ p (W.chi σ θ p) +
    W.size₁ σ θ p (W.kappa σ θ p) + |W.d σ θ p|) := by
  have h₁ : 0 ≤ W.size₂ σ θ p (W.chi σ θ p) := Real.sqrt_nonneg _
  have h₂ : 0 ≤ W.size₁ σ θ p (W.kappa σ θ p) := Real.sqrt_nonneg _
  have h₃ := abs_nonneg (W.d σ θ p)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [W.generator_size,mul_pow,Real.sq_sqrt zero_le_two,← sq_abs (W.d σ θ p)]
  nlinarith [mul_nonneg h₁ h₂,mul_nonneg h₁ h₃,mul_nonneg h₂ h₃]

/-- `|DL| ≤ √2 (|χ| + |κ| + |d| + |k| + |a|)`. -/
theorem generator_bound : W.derivativeSize σ θ (W.L σ θ) p ≤ √2 * W.observerSum σ θ p := by
  refine (W.generator_le σ θ p).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2))
  have h₁ : 0 ≤ D.secondSize p := Real.sqrt_nonneg _
  have h₂ : 0 ≤ D.accelSize p := Real.sqrt_nonneg _
  rw [W.observerSum_eq]
  linarith

theorem derivativeSize_sub_le {X Y Z : ∀ p : D.times × Space, TangentSpace A p}
    (h : ∀ x, D.nabla X p x = D.nabla Y p x - D.nabla Z p x) :
    W.derivativeSize σ θ X p ≤ W.derivativeSize σ θ Y p + W.derivativeSize σ θ Z p := by
  let r (i : Fin 4) : TangentSpace A p := (Fin.cons (W.L σ θ p) fun i => W.screenE σ θ i p :
    Fin 4 → TangentSpace A p) i
  have hs (X : ∀ p : D.times × Space, TangentSpace A p) : W.derivativeSize σ θ X p =
      √(∑ x : Fin 4 × Fin 4, D.field p (D.nabla X p (r x.1)) (D.setting.e x.2 p) ^ 2) := by
    have h₁ := Fin.sum_univ_succ (n := 3) fun i : Fin 4 =>
      ∑ j : Fin 4, D.field p (D.nabla X p (r i)) (D.setting.e j p) ^ 2
    refine congrArg Real.sqrt ?_
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ h₁.symm
    exact congrArg₂ (· + ·) (D.observer_sum p _)
      (Finset.sum_congr rfl fun i _ => D.observer_sum p _)
  have hn : √(∑ x : Fin 4 × Fin 4, D.field p (D.nabla Z p (r x.1)) (D.setting.e x.2 p) ^ 2) =
      √(∑ x : Fin 4 × Fin 4, (-D.field p (D.nabla Z p (r x.1)) (D.setting.e x.2 p)) ^ 2) :=
    congrArg Real.sqrt (Finset.sum_congr rfl fun x _ => (neg_sq _).symm)
  rw [hs X,hs Y,hs Z,hn]
  refine (congrArg Real.sqrt (Finset.sum_congr rfl fun x _ => ?_)).trans_le (length_add _ _)
  rw [h,map_sub,_root_.sub_apply,sub_eq_add_neg]

/-- `|DV| ≤ √2 (|χ| + |κ| + |d| + |k| + |a|)`. -/
theorem normal_bound : W.derivativeSize σ θ (W.V σ θ) p ≤ √2 * W.observerSum σ θ p := by
  have hs : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have h₁ : 0 ≤ D.secondSize p := Real.sqrt_nonneg _
  have h₂ : 0 ≤ D.accelSize p := Real.sqrt_nonneg _
  have hV (x : TangentSpace A p) :
      D.nabla (W.V σ θ) p x = D.nabla (W.L σ θ) p x - D.nabla D.unit p x := by
    have h : D.nabla (D.unit + W.V σ θ) p x = D.nabla D.unit p x + D.nabla (W.V σ θ) p x :=
      Strichartz.derivative_add D.setting D.smooth_unit (W.smooth_V σ θ) p x
    exact eq_sub_of_add_eq' h.symm
  calc W.derivativeSize σ θ (W.V σ θ) p
      ≤ W.derivativeSize σ θ (W.L σ θ) p + W.derivativeSize σ θ D.unit p :=
        W.derivativeSize_sub_le σ θ p hV
    _ ≤ √2 * (W.size₂ σ θ p (W.chi σ θ p) + W.size₁ σ θ p (W.kappa σ θ p) + |W.d σ θ p|) +
          (D.accelSize p + D.secondSize p) :=
        add_le_add (W.generator_le σ θ p) (W.unit_size σ θ p)
    _ ≤ _ := by
        rw [W.observerSum_eq]
        nlinarith [mul_nonneg (sub_nonneg.mpr hs) (add_nonneg h₁ h₂)]

/-! ### Section bounds on time windows -/

theorem lapse_mem (p : D.times × Space) :
    lapse A D.field (cutClock D.times) p ∈ Icc (1/2 : ℝ) 1 := by
  rw [D.lapse_eq]
  exact D.lapse _ ⟨p.1.property,mem_univ _⟩

theorem section_continuous (i : Fin 5) : Continuous (W.sectionSize σ θ (Fin.natAdd 3 i)) := by
  have hc {f : D.times × Space → ℝ} (h : SmoothScalar A f) : Continuous f :=
    (Coarea.scalar_contMDiff h).continuous
  match i with
  | 0 => exact size₂_continuous fun Y Z hY hZ => W.smooth_chi σ θ hY hZ
  | 1 => exact size₁_continuous fun Y hY => W.smooth_kappa σ θ hY
  | 2 => exact (hc (W.smooth_d σ θ)).abs
  | 3 => exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ =>
        (hc (D.smooth_second (D.setting.smooth i.succ) (D.setting.smooth j.succ))).pow 2)
  | 4 => exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      (hc (D.smooth_accel (D.setting.smooth i.succ))).pow 2)

/-- The part of the closed slab over a time window. -/
def window (D : UniformProduct S Λ) (r s : ℝ) : Set (D.times × Space) :=
  {p | cutClock D.times p ∈ Icc r s}

theorem window_measurable (r s : ℝ) : MeasurableSet (window D r s) :=
  (measurable_subtype_coe.comp measurable_fst) measurableSet_Icc

variable {v r s : ℝ}

/-- Tonelli on the face: a bound of the section integrals holds on the time window with the length
of the window as the factor. -/
theorem lintegral_window {g : D.times × Space → ℝ≥0∞} (hg : Measurable g)
    (hrs : Icc r s ⊆ Icc 0 S) {M : ℝ≥0∞}
    (h : ∀ t ∈ Icc r s, ∫⁻ p, g p ∂W.area σ θ v t ≤ M) :
    ∫⁻ p in window D r s, g p ∂W.faceMeasure σ θ v ≤ ENNReal.ofReal (s-r) * M := by
  let C := FaceChart.angular W σ θ (planeBasis θ) v
  have hm := window_measurable (D := D) r s
  have hG : Measurable ((window D r s).indicator g) := hg.indicator hm
  have hn : Measurable fun p : D.times × Space =>
      ENNReal.ofReal (lapse A D.field (cutClock D.times) p) :=
    ENNReal.measurable_ofReal.comp D.temporal.lapse_continuous.measurable
  rw [← lintegral_indicator hm,W.lintegral_faceMeasure σ θ v hG]
  calc _ ≤ ∫⁻ t in Icc 0 S, (Icc r s).indicator (fun _ => M) t := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        by_cases hr : t ∈ Icc r s
        · rw [indicator_of_mem hr]
          refine (lintegral_mono fun p => ?_).trans (h t hr)
          exact (mul_le_mul' (indicator_le_self _ _ _)
            (ENNReal.ofReal_le_one.mpr (lapse_mem p).2)).trans_eq (mul_one _)
        · rw [indicator_of_notMem hr,C.lintegral_area ht (f := fun p =>
            (window D r s).indicator g p * ENNReal.ofReal (lapse A D.field (cutClock D.times) p))
              (hG.mul hn)]
          refine ((lintegral_congr fun y => ?_).trans lintegral_zero).le
          have hy : C.Φ (t,y) ∉ window D r s := fun hy => hr (by
            have he := C.over_time (t,y) ⟨ht,mem_univ y⟩
            change (C.Φ (t,y)).1.val ∈ Icc r s at hy
            rwa [he] at hy)
          rw [indicator_of_notMem hy,zero_mul,zero_mul]
    _ = _ := by
        rw [lintegral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
          inter_eq_left.mpr hrs,setLIntegral_const,Real.volume_Icc,mul_comm]

/-- A bound of the section norms gives the bound of the norm on the time window. -/
theorem window_norm {g : D.times × Space → ℝ} (hg : Measurable g) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hq' : q ≠ ⊤) (hrs : Icc r s ⊆ Icc 0 S) {M : ℝ≥0∞}
    (h : ∀ t ∈ Icc r s, eLpNorm g q (W.area σ θ v t) ≤ M) :
    eLpNorm g q ((W.faceMeasure σ θ v).restrict (window D r s)) ≤
      ENNReal.ofReal (s-r) ^ (1/q.toReal) * M := by
  have hp : 0 < q.toReal := ENNReal.toReal_pos hq hq'
  have hb := W.lintegral_window σ θ (g := fun p => ‖g p‖ₑ ^ q.toReal) (hg.enorm.pow_const _) hrs
    (M := M ^ q.toReal) fun t ht => by
      have hh := ENNReal.rpow_le_rpow (h t ht) hp.le
      rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal hq hq',← ENNReal.rpow_mul,one_div,
        inv_mul_cancel₀ hp.ne',ENNReal.rpow_one] at hh
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq hq']
  refine (ENNReal.rpow_le_rpow hb (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,mul_one_div_cancel hp.ne',
    ENNReal.rpow_one]

theorem window_univ : window D 0 S = univ := eq_univ_of_forall fun p => p.1.property

private theorem cubic {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : Measurable g) {M : ℝ≥0∞} (h₂ : eLpNorm g 2 μ ≤ M) (h₄ : eLpNorm g 4 μ ≤ M) :
    eLpNorm g 3 μ ≤ M := by
  have he : ENNReal.ofReal (1-2/3) / 2 + ENNReal.ofReal (2/3) / 4 = (3:ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_ofNat 3,← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_div_of_pos (by norm_num),← ENNReal.ofReal_div_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  refine (Sequence.interpolation hg.norm (θ := 2/3) ⟨by norm_num,by norm_num⟩ he).trans ?_
  calc _ ≤ M ^ (1-2/3 : ℝ) * M ^ (2/3 : ℝ) := mul_le_mul'
        (ENNReal.rpow_le_rpow h₂ (by norm_num)) (ENNReal.rpow_le_rpow h₄ (by norm_num))
    _ = M := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),sub_add_cancel,
          ENNReal.rpow_one]

/-- **Observer derivatives on the face.** The hypothesis bounds the section norms of
`χ, κ, d, k, a` in `L²` and `L⁴`. The set `B` is any restriction of the face. -/
theorem null_derivatives {M : ℝ} (h : ∀ q : ℝ≥0∞, q = 2 ∨ q = 4 → ∀ t ∈ Icc 0 S,
      ∑ i : Fin 5, eLpNorm (W.sectionSize σ θ (Fin.natAdd 3 i)) q (W.area σ θ v t) ≤
        ENNReal.ofReal M) (B : Set (D.times × Space)) :
    eLpNorm (W.derivativeSize σ θ (W.L σ θ)) 3 ((W.faceMeasure σ θ v).restrict B) +
      eLpNorm (W.derivativeSize σ θ (W.V σ θ)) 3 ((W.faceMeasure σ θ v).restrict B) ≤
        ENNReal.ofReal (4*M) := by
  have hc : Continuous (W.observerSum σ θ) :=
    continuous_finsetSum _ fun i _ => W.section_continuous σ θ i
  have hs (q : ℝ≥0∞) (hq : q = 2 ∨ q = 4) (t : ℝ) (ht : t ∈ Icc 0 S) :
      eLpNorm (W.observerSum σ θ) q (W.area σ θ v t) ≤ ENNReal.ofReal M := by
    have h₁ : 1 ≤ q := by rcases hq with rfl | rfl <;> norm_num
    have he : W.observerSum σ θ = ∑ i : Fin 5, W.sectionSize σ θ (Fin.natAdd 3 i) :=
      funext fun p => (Finset.sum_apply p _ _).symm
    rw [he]
    exact (eLpNorm_sum_le (fun i _ => (W.section_continuous σ θ i).aestronglyMeasurable) h₁).trans
      (h q hq t ht)
  have hf : eLpNorm (W.observerSum σ θ) 3 (W.faceMeasure σ θ v) ≤ ENNReal.ofReal M := by
    have hw := W.window_norm σ θ (v := v) hc.measurable (q := 3) (by norm_num) (by norm_num)
      (Subset.refl (Icc 0 S)) fun t ht =>
        cubic hc.measurable (hs 2 (.inl rfl) t ht) (hs 4 (.inr rfl) t ht)
    rw [window_univ,Measure.restrict_univ,sub_zero] at hw
    refine hw.trans ((mul_le_mul' (ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr D.time)
      (by positivity)) le_rfl).trans_eq (one_mul _))
  have hd {g : D.times × Space → ℝ} (h₀ : ∀ p, 0 ≤ g p)
      (hg : ∀ p, g p ≤ √2 * W.observerSum σ θ p) :
      eLpNorm g 3 ((W.faceMeasure σ θ v).restrict B) ≤ ENNReal.ofReal 2 * ENNReal.ofReal M := by
    have hn : 0 ≤ √2 := Real.sqrt_nonneg 2
    have ho (p : D.times × Space) : 0 ≤ W.observerSum σ θ p := by
      rw [W.observerSum_eq]
      have h₁ : 0 ≤ W.size₂ σ θ p (W.chi σ θ p) := Real.sqrt_nonneg _
      have h₂ : 0 ≤ W.size₁ σ θ p (W.kappa σ θ p) := Real.sqrt_nonneg _
      have h₃ : 0 ≤ D.secondSize p := Real.sqrt_nonneg _
      have h₄ : 0 ≤ D.accelSize p := Real.sqrt_nonneg _
      positivity
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := W.observerSum σ θ) (c := √2)
      (.of_forall fun p => ?_) 3).trans ?_
    · rw [Real.norm_of_nonneg (h₀ p),Real.norm_of_nonneg (ho p)]
      exact hg p
    · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
        ((eLpNorm_mono_measure (W.observerSum σ θ) Measure.restrict_le_self).trans hf)
      exact (Real.sqrt_le_sqrt (by norm_num : (2:ℝ) ≤ 2^2)).trans_eq (Real.sqrt_sq zero_le_two)
  refine (add_le_add (hd (fun p => Real.sqrt_nonneg _) (W.generator_bound σ θ))
    (hd (fun p => Real.sqrt_nonneg _) (W.normal_bound σ θ))).trans_eq ?_
  rw [← add_mul,← ENNReal.ofReal_add zero_le_two zero_le_two,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- On the singleton window every norm of the face is zero. -/
theorem singleton_norm (g : D.times × Space → ℝ) (q : ℝ≥0∞) (t : ℝ) :
    eLpNorm g q ((W.faceMeasure σ θ v).restrict (window D t t)) = 0 := by
  have h : (W.faceMeasure σ θ v) (window D t t) = 0 := by
    have he : window D t t = {p | cutClock D.times p = t} := by
      ext p
      rw [window,Icc_self]
      rfl
    rw [he]
    exact W.faceMeasure_time σ θ v t
  rw [Measure.restrict_eq_zero.mpr h,eLpNorm_measure_zero]

end SignedFaces

end Curvature.Optical
